// Gen's methods for function definitions; imports, axioms, attributes and
// predicates.
#include "irgen/Gen.h"
#include "syntax/NamedStates.h"

namespace pia::irgen {

void Gen::genFunction(const std::string &name) {
  auto it = sigs_.find(name);
  if (it == sigs_.end() || it->second.isGeneric())
    return;
  sema::FuncSig &sig = it->second;
  struct ArgScope {
    std::set<const void *> &records, saved;
    ~ArgScope() { records = std::move(saved); }
  } argScope{argRecords_, std::exchange(argRecords_, {})};
  // A lambda lifted from a cost clause reads `cost of` on its counter.
  std::string savedCounter = costCounter_;
  if (auto c = lambdaCounter_.find(name); c != lambdaCounter_.end())
    costCounter_ = c->second;
  struct CounterScope {
    std::string &s, saved;
    ~CounterScope() { s = saved; }
  } counterScope{costCounter_, savedCounter};
  ensureStaticParams(sig);
  struct ItemScope {
    sema::FuncSig &sig;
    const Node *saved;
    ~ItemScope() { sig.item = saved; }
  } itemScope{sig, sig.item};
  std::map<std::string, StaticInstance> entryInstances;
  if (options_.moduleState && !options_.moduleState->families.empty() &&
      !prepareStatics(sig, entryInstances))
    return;
  const Node &item = *sig.item;
  if (sig.viewResult && sig.resultLender.empty() && !sig.lentFromRegion) {
    fail(*item.kids[1], "a view is lent from its container, so its result "
                        "says from which parameter, as in ': borrowed(m) "
                        "view'");
    return;
  }
  // A generic function from another module's interface sees that
  // module's functions, as its own body did there (ADR 0039), and so does
  // a lambda in it.
  AdlScope adl(adlModule_, scopeModule(item));
  // An instance at records of other modules sees their functions too,
  // which meet the requirements its constraints promise (overloadSet).
  std::vector<Type> typeArgs;
  typeArgs.reserve(sig.typeArgs.size());
  for (const auto &[n, t] : sig.typeArgs)
    typeArgs.push_back(t);
  struct ArgModules {
    std::vector<std::string> &slot, saved;
    ~ArgModules() { slot = std::move(saved); }
  } argModules{argModules_,
               std::exchange(argModules_, recordModules(typeArgs))};
  // A box's call through its union (ADR 0046) assumes that the object's
  // requirement is the erased one: the use check at widen proved it meets
  // the contract, which is all a caller is told.
  struct TrustScope {
    bool &t;
    bool saved;
    ~TrustScope() { t = saved; }
  } trustScope{trusted_, trusted_};
  if (hasFlag(item, "box_trusted"))
    trusted_ = true;
  llvm::SaveAndRestore<const Node *> itemNow(itemNow_, &item);
  // A proof over a type's unknown size takes it to be at least a byte, so it
  // says nothing of a function that found one to be 0 (dischargedByGeneric).
  struct BytesScope {
    Gen &g;
    const std::string &name;
    bool saved;
    ~BytesScope() {
      if (g.noBytes_)
        if (auto f = g.module_.lookupSymbol<mlir::func::FuncOp>(name))
          f->setAttr("pia.no_bytes", g.b_.getUnitAttr());
      g.noBytes_ = saved;
    }
  } bytesScope{*this, name, std::exchange(noBytes_, false)};
  Location l = loc(item);
  // An instance's body sees its type parameters as their arguments.
  struct TypeScope {
    sema::TypeResolver &types;
    std::vector<std::map<std::string, Type>> saved;
    ~TypeScope() { types.replaceTypeScopes(std::move(saved)); }
  } typeScope{types_, types_.replaceTypeScopes({})};
  pushTypesOf(sig);
  adapted_ = sig.adapted;
  adapterFor_ = sig.adapterFor;
  llvm::SaveAndRestore<bool> instance(inInstance_, !sig.typeArgs.empty());
  llvm::SaveAndRestore<std::vector<Type>> types(instanceTypes_, typeArgs);

  llvm::SmallVector<Type> argTypes;
  for (const sema::Param &p : sig.params)
    argTypes.push_back(p.type);
  // The result, then the final value of each threaded parameter.
  auto resultTypes = [&](Type t) {
    llvm::SmallVector<Type> out;
    if (t && !isUnit(t))
      out.push_back(t);
    for (size_t i : threaded(sig))
      out.push_back(sig.params[i].type);
    return out;
  };

  b_.setInsertionPointToEnd(module_.getBody());
  auto fn = create<mlir::func::FuncOp>(
      l, sig.name, b_.getFunctionType(argTypes, resultTypes(sig.result)));
  // An instance is internal: C calls the generic's instances only through
  // Pia functions, which name concrete types.
  if (!sig.typeArgs.empty())
    fn.setPrivate();
  // The states and statics it takes, which the verifier compares where it
  // matches an instance to its generic's proof (dischargedByGeneric).
  llvm::SmallVector<mlir::Attribute> statics;
  for (const sema::Param &p : sig.params)
    if (p.isStatic)
      statics.push_back(b_.getStringAttr(p.name));
  if (!statics.empty())
    fn->setAttr("pia.statics", b_.getArrayAttr(statics));
  // Those that only one task may use, by which a function that takes them is
  // one task's too.
  llvm::SmallVector<mlir::Attribute> tasks;
  for (const sema::Param &p : sig.params)
    if (p.isStatic && !perThread(p.name) && !lockedState(p.name) &&
        !sidedState(p.name))
      tasks.push_back(b_.getStringAttr(p.name));
  if (!tasks.empty())
    fn->setAttr("pia.task_statics", b_.getArrayAttr(tasks));
  if (resultAttr(sig.item, "spreads"))
    fn->setAttr("pia.may_spread", b_.getUnitAttr());
  // And those it may change without taking them (shareStatics).
  if (const Options::StaticFootprints *fp = options_.footprints) {
    if (fp->reenters.count(sig.name))
      fn->setAttr("pia.may_reenter", b_.getUnitAttr());
    if (auto it = fp->changes.find(sig.name); it != fp->changes.end())
      fn->setAttr("pia.may_change",
                  b_.getStrArrayAttr(llvm::SmallVector<llvm::StringRef>(
                      it->second.begin(), it->second.end())));
  }
  // An instance at concrete types, which the verifier counts against its
  // generic's proof (ADR 0043). A lemma's instance is one too, so that a
  // generic function that calls a generic lemma is still an instance of
  // its own proof at each instance.
  if (!sig.typeArgs.empty() && !checking_) {
    for (auto &[n, t] : sig.typeArgs)
      noteArgRecords(t);
    bool concrete = true;
    for (auto &[n, t] : sig.typeArgs)
      concrete &= !standIns_.contains(t);
    if (concrete) {
      fn->setAttr("pia.instance_of",
                  b_.getStringAttr(llvm::StringRef(sig.name).split('<').first));
      // Its types, by which the verifier finds the use checks it rests
      // on (trustItems).
      llvm::SmallVector<mlir::Attribute> args;
      for (auto &[n, t] : sig.typeArgs)
        if (t)
          args.push_back(b_.getStringAttr(sema::typeName(t)));
      fn->setAttr("pia.type_args", b_.getArrayAttr(args));
      setStaticSpans(fn, sig.name);
    }
  }
  // The types a proof, or a generic's copy in one, is made at, by which
  // the verifier finds what the concepts it assumes are at them.
  if (!sig.typeArgs.empty() && checking_) {
    llvm::SmallVector<mlir::Attribute> args;
    for (auto &[n, t] : sig.typeArgs)
      if (t)
        args.push_back(b_.getStringAttr(sema::typeName(t)));
    fn->setAttr("pia.type_args", b_.getArrayAttr(args));
    setStaticSpans(fn, sig.name);
  }
  // A specialisation of a higher-order function proved once is an
  // instance of that proof (ADR 0044, step 6).
  if (auto p = provedBy_.find(llvm::StringRef(sig.name).split('<').first.str());
      p != provedBy_.end()) {
    // A function argument that is another proof's stand-in for its own
    // function parameter makes it part of that proof too, even with no
    // type arguments (#1434).
    bool concrete = !llvm::StringRef(sig.name).contains("type#standin#");
    for (auto &[n, t] : sig.typeArgs)
      concrete &= !standIns_.contains(t);
    if (concrete && !checking_)
      fn->setAttr("pia.instance_of", b_.getStringAttr(p->second));
    // At another proof's stand-ins, it is part of that proof, which then
    // holds only if this one's does (the verifier checks both).
    else if (!concrete)
      fn->setAttr("pia.proved_by", b_.getStringAttr(p->second));
  }
  // A spec function copied from another module's interface is proved by
  // that module; here it is only unfolded (ADR 0039).
  if (sig.typeArgs.empty() && hasFlag(item, "spec"))
    if (std::string from = fromModule(item); !from.empty())
      fn->setAttr("pia.spec_from", b_.getStringAttr(from));
  // A law or requirement contract that the concept's module proved.
  if (auto a = assertClaims_.find(sig.name); a != assertClaims_.end())
    fn->setAttr("pia.assert_claim", b_.getStringAttr(a->second));
  if (auto c = certified_.find(sig.name); c != certified_.end())
    fn->setAttr("pia.certified", b_.getStringAttr(c->second));
  if (auto u = useChecks_.find(sig.name); u != useChecks_.end())
    fn->setAttr("pia.use_check", b_.getStringAttr(u->second));
  // A function reference's wrapper: callers see only the arrow's
  // contract, not the body (ADR 0071, section 3).
  if (proxies_.count(sig.name))
    fn->setAttr("pia.proxy", b_.getUnitAttr());
  if (isStructuralEq(sig))
    fn->setAttr("pia.structural_eq", b_.getUnitAttr());
  // A box's pack and calls (ADR 0046, the cache-line amendment): their
  // bodies are the box's own ops, and callers see only their contracts,
  // which the use check at widen justifies.
  // So are a generator's frame and its steps (#77), which the proof of
  // its body justifies.
  if (boxOp(item).kind != BoxOp::None || generatorOf(item))
    fn->setAttr("pia.proxy", b_.getUnitAttr());
  const bool suspends = hasFlag(item, kSuspends);
  if (suspends)
    fn->setAttr("pia.suspends", b_.getUnitAttr());
  if (syntax::allowsBlocking(item))
    fn->setAttr("pia.may_block", b_.getUnitAttr());
  // An imported generator, or a function that suspends, was proved by its
  // own module.
  if ((suspends || hasFlag(item, "generator_body") ||
       hasFlag(item, irgen::kFrameFunction)) &&
      !hasFlag(item, "spec") && !fromModule(item).empty())
    fn->setAttr("pia.generic_imported", b_.getUnitAttr());
  // The sequence a generator yields, which only its proof has.
  if (llvm::StringRef(item.flags).contains("generator_body") &&
      !sig.params.empty())
    fn.setArgAttr(sig.params.size() - 1, "pia.sequence", b_.getUnitAttr());
  if (references_.count(sig.name))
    fn->setAttr("pia.reference", b_.getUnitAttr());
  if (auto e = exports_.find(sig.name); e != exports_.end()) {
    // Its callers pass only what its interface shows, so the state it
    // reaches is bound by a wrapper (sema/State.cpp), or not at all. One
    // that suspends is exported with its code, which its callers inline.
    if (!suspends && llvm::any_of(sig.params, [](const sema::Param &p) {
          return p.isStatic;
        }))
      fail(item, cat("'", sig.source(),
                     "' reaches a static that no wrapper "
                     "binds for its callers; this is a bug in piac"));
    fn->setAttr(PiaDialect::getExportAttrName(), b_.getStringAttr(e->second));
    if (abiC_.count(sig.name))
      fn->setAttr(PiaDialect::getAbiCAttrName(), b_.getUnitAttr());
    if (auto n = linkNames_.find(sig.name); n != linkNames_.end())
      fn->setAttr("pia.link_name", b_.getStringAttr(n->second));
  }
  // The parameters the function hands back after its result, which
  // codegen may pass by reference instead (codegen/ByReference.h).
  for (size_t i : threaded(sig))
    fn.setArgAttr(i, "pia.threaded", b_.getUnitAttr());
  // A generator writes to nothing it borrows, so stepping its frame leaves
  // the slices in it as they are (#77).
  for (size_t i = 0; i < sig.params.size(); ++i)
    if (isFrame(sig.params[i].type))
      fn.setArgAttr(i, "pia.stores_nothing", b_.getUnitAttr());
  for (size_t i = 0; i < sig.params.size(); ++i) {
    if (!sig.params[i].modifiers.empty())
      fn.setArgAttr(i, PiaDialect::getModifiersAttrName(),
                    b_.getStringAttr(sig.params[i].modifiers));
    // Codegen erases a spec parameter, and the arguments calls pass for
    // it (ADR 0058).
    if (sig.params[i].spec)
      fn.setArgAttr(i, PiaDialect::getSpecStateAttrName(), b_.getUnitAttr());
    if (auto marks = mayWriteLeaves(sig.params[i]))
      fn.setArgAttr(i, "pia.may_write", marks);
    if (auto marks = oneAddresses(sig.params[i].type))
      fn.setArgAttr(i, PiaDialect::getOneAddressAttrName(), marks);
    if (sig.params[i].isStatic)
      fn.setArgAttr(i, "pia.static", b_.getUnitAttr());
    if (sig.params[i].isStatic && perThread(sig.params[i].name))
      fn.setArgAttr(i, "pia.per_thread", b_.getStringAttr(sig.params[i].name));
  }
  markApart(fn, sig);
  if (sig.result && !isUnit(sig.result))
    if (auto marks = oneAddresses(sig.result))
      fn.setResultAttr(0, PiaDialect::getOneAddressAttrName(), marks);
  Block *entry = fn.addEntryBlock();
  b_.setInsertionPointToStart(entry);

  scopes_.clear();
  regionBindings_.clear();
  // Each function has its own counters (ADR 0062); an instance made while
  // another function is generated leaves that one's alone.
  struct CostScope {
    std::vector<Counter> &costs;
    std::string &symbol;
    bool &ok;
    bool &sadd;
    std::vector<Counter> saved;
    std::string savedSymbol;
    bool savedOk;
    bool savedSadd;
    ~CostScope() {
      costs = std::move(saved);
      symbol = std::move(savedSymbol);
      ok = savedOk;
      sadd = savedSadd;
    }
  } costScope{costs_,    costSymbol_,       spentOk_,
              costSadd_, std::move(costs_), std::move(costSymbol_),
              spentOk_,  costSadd_};
  costs_.clear();
  costSymbol_ = sig.name;
  struct SelfScope {
    const sema::FuncSig *&s, *saved;
    ~SelfScope() { s = saved; }
  } selfScope{stackSelf_, std::exchange(stackSelf_, &sig)};
  spentOk_ = false;
  DebugRegion debugRegion(debugRegion_, nullptr);
  struct DebugSetsScope {
    std::vector<mlir::Attribute> &sets, saved;
    ~DebugSetsScope() { sets = std::move(saved); }
  } debugSetsScope{debugSets_, std::exchange(debugSets_, {})};
  struct ContractsScope {
    const Node *&s, *saved;
    ~ContractsScope() { s = saved; }
  } contractsScope{
      costContracts_,
      std::exchange(costContracts_, sig.item && sig.item->kids.size() > 2
                                        ? sig.item->kids[2].get()
                                        : nullptr)};
  // A function that reads `spent` was proved with steps written for the
  // clamped sums, which `sadd` made costlier (HashMap 1.03G -> 1.71G).
  costSadd_ = !sig.item || !mentions(*sig.item, "spent");
  // Which types hold loans is this function's own too: a slice another
  // function was lent says nothing of the slices here.
  struct LentTypeScope {
    std::set<const void *> &types;
    std::set<const void *> saved;
    ~LentTypeScope() { types = std::move(saved); }
  } lentTypeScope{lentTypes_, std::move(lentTypes_)};
  lentTypes_.clear();
  // What the function before was says nothing of these parameters, whose
  // names a debugger shows (#1959).
  ghost_ = false;
  pushScope();
  for (size_t i = 0; i < sig.params.size(); ++i) {
    const sema::Param &p = sig.params[i];
    // The verifier names counterexample values after the parameters, and
    // with `piac -g` the debugger shows them (`debugName`).
    entry->getArgument(i).setLoc(loc(p.loc));
    debugName(entry->getArgument(i), p.name, p.type);
    if (!mlir::isa<mlir::NameLoc>(entry->getArgument(i).getLoc()))
      entry->getArgument(i).setLoc(
          mlir::NameLoc::get(b_.getStringAttr(p.name), loc(p.loc)));
    checkFresh(p.name, p.loc);
    if (bindLiteral(sig, p))
      continue;
    BindingPtr b = bind(p.name, entry->getArgument(i), p.type,
                        sema::hasModifier(p.modifiers, "mutable"));
    b->modifiers = p.modifiers;
    b->isParam = true;
    b->spec = p.spec;
    b->keeps = p.keeps;
    b->entry = entry->getArgument(i);
    for (const std::string &r : p.regions)
      b->lenders.push_back(regionBinding(r));
    // A static's buffer is module state, in the region `program`, which
    // outlives every call: what is borrowed from it may be returned
    // (ADR 0120, section 3).
    if (p.isStatic) {
      b->state = true;
      b->lenders.push_back(regionBinding("program"));
      lendState(b);
    }
    // A parameter of a type with regions, which names none, has one of
    // its own.
    if (p.regions.empty() && holdsRegionField(p.type))
      b->lenders.push_back(viewsOnlyProgram(p.type)
                               ? regionBinding("program")
                               : regionBinding(cat("'", p.name, "'"), p.name));
    // A read-only parameter's slices are its caller's: what is read
    // from it is lent from it, unless its type says which region it
    // borrows from, whose loans its lenders already are (#1456).
    // So is a buffer it lent for writing, and the slices in a record it
    // passes `inout` or `moved`, unless the record owns them (#1763).
    if (!p.isStatic && !p.spec && b->lenders.empty() &&
        (mlir::isa_and_nonnull<SliceType>(p.type) ||
         (!writes(p) && !sema::hasModifier(p.modifiers, "moved")) ||
         !ownsSlicesWithin(p.type) ||
         (sema::hasModifier(p.modifiers, "moved") &&
          !sema::hasModifier(p.modifiers, "mutable") &&
          holdsPlainSlice(p.type))) &&
        holdsSlices(p.type)) {
      b->selfLoan = std::make_shared<Binding>(*b);
      b->selfLoan->selfLent = true;
      b->selfLoan->selfOwned =
          writes(p) || sema::hasModifier(p.modifiers, "moved");
      if (const sema::ModuleState *ms = options_.moduleState)
        b->selfLoan->ofState = ms->states.count(p.name) != 0;
      markSlicesLent(p.type);
    } else if (mlir::isa_and_nonnull<SliceType>(p.type) && !p.spec) {
      // One the function may write: an `if` that chooses between two such
      // slices is as writable as they are.
      markSlicesLent(p.type);
    }
    if (!p.isStatic && !p.spec && p.type && holdsArrays(p.type)) {
      b->arrayLoan = std::make_shared<Binding>(*b);
      b->arrayLoan->selfLent = true;
    }
  }
  // A caller may pass a buffer whose elements already view the parameter
  // it says it borrows from.
  for (const sema::Param &p : sig.params)
    if (!p.lender.empty() && !p.spec)
      if (BindingPtr b = lookup(p.name), from = lookup(p.lender);
          b && from && b != from && holdsViews(b->type))
        addLenders(b->cells, {from});
  // Index types (ADR 0086): a range's bounds are in order, and an array
  // over a range has as many elements as it has positions. A range comes
  // only from a spread, at a collective's call, which is where these
  // hold.
  bool hasRange = false;
  for (const syntax::NodePtr &pn : item.kids[0]->kids) {
    BindingPtr b = pn->kind == NodeKind::Param ? lookup(pn->text) : nullptr;
    if (!b || !b->isParam)
      continue;
    if (b->type == types_.rangeType()) {
      hasRange = true;
      Value lo = create<FieldOp>(l, types_.usize(), b->value, "lo");
      Value hi = create<FieldOp>(l, types_.usize(), b->value, "hi");
      derivedAssume(l, cmp(l, CmpPredicate::le, lo, hi));
      continue;
    }
    const Node *annot = pn->kids.empty() ? nullptr : pn->kids[0].get();
    if (!annot || annot->kind != NodeKind::Annot ||
        annot->kids[1]->kind != NodeKind::ArrayType)
      continue;
    const Node &len = *annot->kids[1]->kids[1];
    BindingPtr r = len.kind == NodeKind::Name || len.kind == NodeKind::TypeName
                       ? lookup(len.text)
                       : nullptr;
    if (!r || !r->isParam || r->type != types_.rangeType())
      continue;
    b->over = r;
    Value lo = create<FieldOp>(l, types_.usize(), r->value, "lo");
    Value hi = create<FieldOp>(l, types_.usize(), r->value, "hi");
    Value n = create<FromIndexOp>(
        l, types_.usize(), create<LenOp>(l, b_.getIndexType(), b->value));
    // In usize, not as exact integers: the bounds goals compare
    // bit-vectors, and a fact that converts them to integers is one Z3
    // gives up on. `lo <= hi` makes the wrapping subtraction exact.
    Value count = exactWrap(
        create<SubOp>(l, types_.usize(), hi, lo,
                      OverflowModeAttr::get(&ctx_, OverflowMode::wrap)));
    derivedAssume(l, cmp(l, CmpPredicate::eq, n, count));
  }
  // An instance's value parameters are constants: `n` is 8 in the
  // instance of `last` for a `row 8 r` (ADR 0074).
  for (const std::string &name : sig.valueParams) {
    auto a = sig.typeArgs.find(name);
    if (a == sig.typeArgs.end() || sema::isLiteralParam(name))
      continue;
    // A whole shape, `s` in `(a : matrix s r)`.
    if (auto tuple = mlir::dyn_cast<mlir::TupleType>(a->second)) {
      llvm::SmallVector<llvm::APInt> extents;
      for (Type e : tuple.getTypes())
        extents.push_back(mlir::cast<IntType>(e).getLo());
      auto [value, type] = shapeConstant(l, extents);
      bind(name, value, type, false);
      continue;
    }
    auto single = mlir::dyn_cast<IntType>(a->second);
    if (!single || single.getLo() != single.getHi())
      continue;
    llvm::APInt v = single.getLo().sextOrTrunc(kWidth);
    Type t = v.isNegative() ? types_.builtin("i64") : types_.usize();
    bind(name,
         create<ConstantOp>(l, t,
                            b_.getIntegerAttr(b_.getIntegerType(kWidth), v)),
         t, false)
        ->isValueParam = true;
  }

  overflow_ = OverflowMode::proof;
  fpFlags_ = mlir::arith::FastMathFlags::none;
  fuel_ = 0;
  claim_.clear();
  opaque_ = false;
  owns_.clear();
  variadic_.reset();
  stackNode_ = nullptr;
  frameNode_ = nullptr;
  lower_ = nullptr;
  collective_ = nullptr;
  case_ = nullptr;
  deref_ = nullptr;
  threadsafe_ = nullptr;
  anyOrder_ = nullptr;
  blocking_ = nullptr;
  acquires_ = nullptr;
  serial_ = nullptr;
  length_ = nullptr;
  solver_.clear();
  ghost_ = false;
  triggers_.clear();
  const Node &ret = *item.kids[1];
  if (ret.kind == NodeKind::RetAnnot && ret.kids.size() > 1 &&
      !genAttributes(*ret.kids[1]))
    return;
  // `@solver(...)`: how Z3 solves this function's goals (ADR 0036).
  if (!solver_.empty())
    fn->setAttr("pia.solver", b_.getStringAttr(solver_));
  bool isSpec = hasFlag(item, "spec"), isLemma = hasFlag(item, "lemma");
  bool isAxiom = hasFlag(item, "axiom");
  ghost_ = isSpec || isLemma || isAxiom;
  // A theory's members are named `T.x` (ADR 0036).
  if (hasFlag(item, "theory")) {
    // An imported theory's are `M.T.x` (ADR 0088), so the theory is
    // everything before the member's name.
    std::string theory = llvm::StringRef(sig.name).rsplit('.').first.str();
    // An instance of a theory over types' member, `T.f<u32>` (#1404),
    // belongs to T's instance `T<u32>`, beside its axioms at u32.
    std::string args;
    if (auto g = theoryInfo_.genericMemberOf.find(genericNameOf(sig));
        g != theoryInfo_.genericMemberOf.end()) {
      theory = g->second;
      args = sig.name.substr(genericNameOf(sig).size());
      // Its axioms hold at every argument, so a generic's proof over
      // stand-ins may use them, not only its concepts' theories.
      fn->setAttr("pia.theory_over_types", b_.getUnitAttr());
    }
    fn->setAttr("pia.theory", b_.getStringAttr(theory + args));
    if (auto d = theoryInfo_.declared.find(theory);
        isAxiom && d != theoryInfo_.declared.end()) {
      fn->setAttr("pia.one_point",
                  b_.getStringAttr(d->second.oneValue ? "allow" : "ask"));
      fn->setAttr("pia.theory_at", mlir::cast<mlir::Attribute>(
                                       mlir::LocationAttr(loc(d->second.loc))));
    }
    if (auto m = theoryInfo_.modelled.find(theory);
        m != theoryInfo_.modelled.end())
      fn->setAttr("pia.modelled", b_.getStringAttr(m->second));
    else if (auto l = theoryInfo_.leanModelled.find(theory);
             l != theoryInfo_.leanModelled.end())
      fn->setAttr("pia.modelled", b_.getStringAttr(l->second));
    else if (theoryInfo_.boxModelled.count(theory))
      fn->setAttr("pia.modelled", b_.getStringAttr("widen"));
    else if (theoryInfo_.importModelled.count(theory))
      fn->setAttr("pia.modelled", b_.getStringAttr("imported"));
    else if (auto f = theoryInfo_.foreignModelled.find(theory);
             f != theoryInfo_.foreignModelled.end())
      fn->setAttr("pia.foreign_model", b_.getStringAttr(f->second));
  }
  // A model's items, and the lemmas that check it, see its definitions;
  // nothing else does (sealing).
  if (auto m = theoryInfo_.modelOf.find(itemNameOf(sig));
      m != theoryInfo_.modelOf.end())
    fn->setAttr("pia.model", b_.getStringAttr(m->second));
  // An `@target(m)` function's proofs see m's values (ADR 0049).
  if (auto t = theoryInfo_.targetOf.find(sig.name);
      t != theoryInfo_.targetOf.end())
    fn->setAttr("pia.target", b_.getStringAttr(t->second));
  if (auto w = theoryInfo_.witnesses.find(sig.name);
      w != theoryInfo_.witnesses.end())
    fn->setAttr("pia.witness_of", b_.getStringAttr(w->second));
  if (auto o = theoryInfo_.obligations.find(itemNameOf(sig));
      o != theoryInfo_.obligations.end())
    fn->setAttr(
        "pia.obligation",
        b_.getStringAttr(cat("the model '", o->second.first,
                             "' meets the axiom '", o->second.second, "'")));
  // The model check's proof that a sort's type has a value (ADR 0102,
  // section 1): a witness's postcondition, or, with no witness, a lemma
  // whose hypotheses the verifier shows satisfiable (`pia.carrier`).
  if (auto c = theoryInfo_.carriers.find(itemNameOf(sig));
      c != theoryInfo_.carriers.end()) {
    fn->setAttr("pia.obligation",
                b_.getStringAttr(cat("the model '", c->second.first,
                                     "' gives the sort '", c->second.second,
                                     "' a type with a value")));
    if (!theoryInfo_.named.count(itemNameOf(sig)))
      fn->setAttr("pia.carrier", b_.getUnitAttr());
    else
      fn->setAttr("pia.case_failure",
                  b_.getStringAttr("the value '@witness' names is not one "
                                   "of the sort's type: it breaks the "
                                   "type's refinements or invariant"));
  }
  if (llvm::StringRef(item.text).ends_with(cat(".", kSearched)))
    fn->setAttr("pia.searched", b_.getUnitAttr());
  if (hasFlag(item, "refutable")) {
    fn->setAttr("pia.refutable", b_.getUnitAttr());
    fn->setAttr("pia.obligation",
                b_.getStringAttr(cat("the claim of '", item.text,
                                     "' does not follow from the axioms")));
  }
  // The check that an axiom can apply (ADR 0102, section 2).
  if (auto a = theoryInfo_.applies.find(itemNameOf(sig));
      a != theoryInfo_.applies.end()) {
    const TheoryInfo::Applies &what = a->second;
    fn->setAttr("pia.applies", b_.getStringAttr(what.axiom));
    fn->setAttr("pia.applies_requires", b_.getStringAttr(what.requirement));
    fn->setAttr(
        "pia.obligation",
        b_.getStringAttr(cat("the axiom '", what.axiom, "' can apply",
                             what.model.empty()
                                 ? std::string()
                                 : cat(" in the model '", what.model, "'"))));
  }
  // The check that an axiom keeps to its steps' guards (ADR 0144, section 1).
  if (auto g = theoryInfo_.guards.find(itemNameOf(sig));
      g != theoryInfo_.guards.end()) {
    llvm::SmallVector<mlir::Attribute> later;
    for (const std::string &a : g->second.later)
      later.push_back(b_.getStringAttr(a));
    fn->setAttr("pia.guards", b_.getStringAttr(g->second.axiom));
    fn->setAttr("pia.guards_without", b_.getArrayAttr(later));
  }
  // A concept's law at a type says which law it is (requirementsUnmet).
  if (auto l = lawClaims_.find(sig.name); l != lawClaims_.end()) {
    fn->setAttr("pia.obligation", b_.getStringAttr(l->second));
    fn->setAttr(
        "pia.case_failure",
        b_.getStringAttr("the functions that meet the concept break this law "
                         "at these values, so the types do not meet it: fix "
                         "them, or call a function that does not ask for the "
                         "concept, such as a sequential loop"));
  }
  // A frame lemma that piac wrote for a `reads` clause (ADR 0060,
  // section 3) says what it checks.
  if (llvm::StringRef(sig.name).ends_with("'frame") && hasFlag(item, "lemma")) {
    std::string f = llvm::StringRef(sig.name).drop_back(6).str();
    fn->setAttr("pia.obligation",
                b_.getStringAttr(cat("'", f,
                                     "' gives the same result for "
                                     "buffers that agree on what it reads")));
    fn->setAttr("pia.assert_claim",
                b_.getStringAttr(cat("'", f,
                                     "' reads only the cells its "
                                     "'reads' clause names")));
  }
  if (!triggers_.empty() && !isAxiom) {
    fail(*triggers_.front(), "@trigger applies only to an axiom");
    return;
  }
  if (case_ && !genCase(*case_, isLemma, fn))
    return;
  // A theory's abstract spec function has no body: to the verifier it is
  // an uninterpreted function (ADR 0036).
  if (hasFlag(item, "abstract")) {
    if (!genGuard(item, sig, fn))
      return;
    fn.setPrivate();
    fn->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
    fn->setAttr(PiaDialect::getAbstractAttrName(), b_.getUnitAttr());
    // A constant of `Target` is a value in code too: codegen puts in the
    // value of the model compiled for (ADR 0049).
    if (isTargetValue(sig))
      fn->setAttr("pia.target_value",
                  b_.getStringAttr(theoryInfo_.modelled.at("Target") +
                                   sig.name.substr(6)));
    return;
  }
  // A parameter whose record type refines its fields holds them: the
  // caller proves them, and the body assumes them (ADR 0036), also one in
  // another module (#2299).
  // So does one of a recursive type, which a contract may make of anything.
  // What code made is of its type, so a call need not show it (#2221).
  for (size_t i = 0; i < sig.params.size(); ++i) {
    llvm::SaveAndRestore recs(recs_, isAxiom ? Recs::none : Recs::all);
    if (!refine(entry->getArgument(i), sig.params[i].type, false))
      return;
  }
  // An imported function's body is in another module (ADR 0039).
  if (hasFlag(item, "import")) {
    // An imported spec function or lemma has no code in its module, so
    // codegen erases calls to it too. The verifier sees an import.
    if (isSpec || isLemma || isAxiom)
      fn->setAttr("pia.import_ghost", b_.getStringAttr(isSpec    ? "spec"
                                                       : isLemma ? "lemma"
                                                                 : "axiom"));
    // An imported collective is split into phases at like a local one:
    // codegen calls it once for the whole spread (ADR 0086). Its module
    // checked its `@collective`.
    if (collectiveAttrOf(&item))
      fn->setAttr("pia.collective", b_.getUnitAttr());
    genImport(item, sig, fn);
    return;
  }
  // Code may take and return spec-only state, which codegen erases, but
  // not in a buffer (ADR 0041).
  if (!ghost_) {
    for (const sema::Param &p : sig.params)
      if (!p.spec && specInBuffer(p.type)) {
        diags_.error(p.loc, cat("the parameter '", p.name, "' has ",
                                specInBufferMessage(p.type)));
        return;
      }
    if (specInBuffer(sig.result)) {
      fail(ret, cat("'", name, "' returns a value of ",
                    specInBufferMessage(sig.result)));
      return;
    }
  }
  if (fuel_ && !isSpec && !isLemma) {
    fail(item, "@fuel applies only to a spec function or a lemma");
    return;
  }
  if (opaque_ && !isSpec) {
    fail(item, "@opaque applies only to a spec function (ADR 0063)");
    return;
  }
  if (opaque_)
    fn->setAttr("pia.opaque", b_.getUnitAttr());
  if (isSpec || isLemma) {
    // Specification code only says what other code means: it cannot
    // write through its parameters (docs/verification.md).
    for (const sema::Param &p : sig.params)
      if (sema::hasModifier(p.modifiers, "out") ||
          sema::hasModifier(p.modifiers, "inout") ||
          sema::hasModifier(p.modifiers, "mutable")) {
        diags_.error(p.loc, cat(std::string("a parameter of a "),
                                (isSpec ? "spec function" : "lemma"),
                                " cannot be out, inout or mutable"));
        return;
      }
    fn->setAttr(isSpec ? PiaDialect::getSpecAttrName()
                       : PiaDialect::getLemmaAttrName(),
                b_.getUnitAttr());
    if (fuel_)
      fn->setAttr(PiaDialect::getFuelAttrName(), b_.getI64IntegerAttr(fuel_));
    // `@claim("...")` names what a lemma's postcondition says, for the
    // report, as a litmus test's lemmas do (ADR 0052).
    if (!claim_.empty())
      fn->setAttr("pia.obligation", b_.getStringAttr(claim_));
  }
  if (!claim_.empty() && !isLemma) {
    fail(item, "@claim applies only to a lemma");
    return;
  }

  if (isAxiom) {
    fn->setAttr(PiaDialect::getAxiomAttrName(), b_.getUnitAttr());
    // An axiom speaks of every value of its parameters' types, and of no
    // other term (#2221).
    for (const auto &p : sig.params)
      if (!quantifyRecursive(p.type))
        return;
    genAxiom(item, sig);
    return;
  }

  // `= by lean T`: a lemma proved in Lean (ADR 0061). Here it is only its
  // contracts, which callers assume; the verifier checks its receipt
  // where it would prove a body.
  if (isLemma && item.kids[3]->kind == NodeKind::ByLean) {
    fn->setAttr("pia.lean", b_.getStringAttr(item.kids[3]->text));
    fn->setAttr("pia.lean_lemma", b_.getStringAttr(item.text));
    genLeanLemma(item, sig);
    return;
  }

  const Node &contracts = *item.kids[2];
  if (!checkLentForms(item, sig, isSpec || isLemma))
    return;
  // What a wrapper's contract says is of the states it binds.
  const bool enters = item.flags.find("state_entry:") != std::string::npos &&
                      !contracts.kids.empty();
  if (enters && !bindStates(item))
    return;
  // So is what a contract says in the first run, where no function takes
  // the statics it names: a generic whose contract alone names one would
  // fail there, and hide what its callers reach (#2424).
  if ((enters || options_.collect) && !bindInstances(item, entryInstances))
    return;
  // A state's slot is full when the function is called (#1254).
  for (size_t i : heldStates(sig))
    create<contract::RequiresOp>(loc(item),
                                 stateHeld(item, entry->getArgument(i)));
  for (const syntax::NodePtr &c : contracts.kids) {
    if (c->kind == NodeKind::Requires) {
      R p = genPredicate(*c->kids[0]);
      if (!p)
        return;
      create<contract::RequiresOp>(loc(*c), p->value);
    } else if (c->kind == NodeKind::Tells) {
      if (!genTells(*c))
        return;
    } else if (c->kind == NodeKind::Decreases) {
      R m = genContractExpr(*c->kids[0], Type());
      if (!m || !isMeasure(*m, *c->kids[0]))
        return;
      create<contract::DecreasesOp>(loc(*c), m->value);
    } else if (c->kind == NodeKind::Reveal) {
      // `with f, g` after the contracts: revealed in the whole body.
      auto fs = revealed(*c);
      if (!fs)
        return;
      for (const std::string &f : *fs)
        create<contract::RevealOp>(loc(*c), f);
    } else if (c->kind == NodeKind::Invariant) {
      fail(*c, "'invariant' belongs to a state, which only the REPL "
               "supports yet (ADR 0031)");
      return;
    } else if (c->kind == NodeKind::Reads) {
      // `reads xs.[lo .. hi]`: the spec function's footprint (ADR 0060,
      // section 3).
      const Node &e = *c->kids[0];
      if (!hasFlag(item, "spec")) {
        fail(*c, "only a spec function says what it reads");
        return;
      }
      bool byOwner = c->kids.size() == 2;
      // `reads xs.[c] where owner.[c] = v`: the cells an owner array
      // gives to v.
      const Node *ownerAt = nullptr, *value = nullptr;
      if (byOwner) {
        // `owner.[c] = v`, as written or as the operator expands it,
        // `eq (owner.[c]) v`.
        const Node &w = *c->kids[1];
        const Node *lhs = nullptr, *rhs = nullptr;
        if (w.kind == NodeKind::Binary && w.text == "=")
          lhs = w.kids[0].get(), rhs = w.kids[1].get();
        else if (w.kind == NodeKind::Apply && w.kids.size() == 3 &&
                 w.kids[0]->kind == NodeKind::Name && w.kids[0]->text == "eq")
          lhs = w.kids[1].get(), rhs = w.kids[2].get();
        if (lhs && e.kind == NodeKind::Index &&
            e.kids[1]->kind == NodeKind::Name && lhs->kind == NodeKind::Index &&
            lhs->kids[0]->kind == NodeKind::Name &&
            lhs->kids[1]->kind == NodeKind::Name &&
            lhs->kids[1]->text == e.kids[1]->text) {
          ownerAt = lhs->kids[0].get();
          value = rhs;
        }
      }
      if (e.kind != NodeKind::Index || e.kids[0]->kind != NodeKind::Name ||
          (!byOwner && e.kids[1]->kind != NodeKind::Range) ||
          (byOwner && !ownerAt)) {
        fail(e, "a footprint is a range of a buffer parameter, as in "
                "'reads xs.[lo .. hi]', or the cells an owner array gives "
                "to a value, as in 'reads xs.[c] where owner.[c] = v'");
        return;
      }
      BindingPtr buf = lookup(e.kids[0]->text);
      if (!buf || !buf->isParam || !elementType(buf->type)) {
        fail(*e.kids[0], "a footprint names a buffer parameter");
        return;
      }
      if (byOwner) {
        BindingPtr owner = lookup(ownerAt->text);
        if (!owner || !owner->isParam || !elementType(owner->type) ||
            !mlir::isa<IntType>(elementType(owner->type))) {
          fail(*ownerAt,
               "a footprint's owner is an array parameter of integers");
          return;
        }
        R v = genContractExpr(*value, Type());
        if (!v)
          return;
        create<contract::ReadsOp>(loc(*c), buf->value, v->value, v->value,
                                  owner->value);
      } else {
        R lo = genContractExpr(*e.kids[1]->kids[0], types_.usize());
        R hi = lo ? genContractExpr(*e.kids[1]->kids[1], types_.usize())
                  : std::nullopt;
        if (!lo || !hi)
          return;
        create<contract::ReadsOp>(loc(*c), buf->value, lo->value, hi->value,
                                  Value());
      }
    }
  }

  if (!genCostClauses(contracts, ghost_))
    return;

  // A spec function's body is specification, like a contract: it may
  // use quantifiers, and it is never compiled.
  const Node &bodyNode = *item.kids[3];
  // The body is the first scope a `?` can leave (ADR 0028).
  struct FrameScope {
    std::deque<Frame> &frames;
    std::deque<Frame> saved;
    ~FrameScope() { frames = std::move(saved); }
  } frameScope{frames_, std::move(frames_)};
  struct MovedScope {
    std::map<BindingPtr, Move> &moved;
    std::map<BindingPtr, Move> saved;
    unsigned &depth, savedDepth;
    ~MovedScope() {
      moved = std::move(saved);
      depth = savedDepth;
    }
  } movedScope{moved_, std::move(moved_), loopDepth_, loopDepth_};
  moved_.clear();
  // An `out` parameter holds nothing until it is assigned (#1953).
  for (const sema::Param &p : sig.params)
    if (BindingPtr b = lookup(p.name); b && ownsPlace(p)) {
      Move none;
      none.at = p.loc;
      none.what = "not assigned";
      none.depth = 0;
      none.unset = true;
      moved_[b] = none;
    }
  // Moves out of buffer elements are this function's own.
  struct ElementScope {
    std::map<const Node *, mlir::Operation *> &moved;
    std::map<const Node *, syntax::SourceLoc> &copied;
    std::map<const Node *, BindingPtr> &roots;
    std::map<const Node *, std::pair<syntax::SourceLoc, Type>> &owners;
    std::map<const Node *, mlir::Operation *> savedMoved;
    std::map<const Node *, syntax::SourceLoc> savedCopied;
    std::map<const Node *, BindingPtr> savedRoots;
    std::map<const Node *, std::pair<syntax::SourceLoc, Type>> savedOwners;
    ~ElementScope() {
      moved = std::move(savedMoved);
      copied = std::move(savedCopied);
      roots = std::move(savedRoots);
      owners = std::move(savedOwners);
    }
  } elementScope{movedOut_,
                 copiedOut_,
                 elementRoots_,
                 copiedOwner_,
                 std::move(movedOut_),
                 std::move(copiedOut_),
                 std::move(elementRoots_),
                 std::move(copiedOwner_)};
  movedOut_.clear();
  copiedOut_.clear();
  elementRoots_.clear();
  copiedOwner_.clear();
  // Reads through a loan held by a record field are this function's own.
  struct LentScope {
    std::map<const Node *, std::pair<syntax::SourceLoc, std::string>> &moves;
    std::map<const Node *, std::pair<syntax::SourceLoc, std::string>> saved;
    ~LentScope() { moves = std::move(saved); }
  } lentScope{lentMoves_, std::move(lentMoves_)};
  lentMoves_.clear();
  // What its numbers are the addresses of is known in this function alone.
  Addresses addressScope(addresses_, {});
  loopDepth_ = 0;
  frames_.clear();
  frames_.emplace_back();
  frames_.back().result = sig.result;
  frames_.back().function = sig.source();
  frames_.back().fallible = fallibleDefers(bodyNode);
  // `drop` itself takes its argument apart rather than dropping it.
  struct DropScope {
    Type &t;
    Type saved;
    ~DropScope() { t = saved; }
  } dropScope{dropping_, dropping_};
  // An instance of a generic drop, `drop<u16>`, is a drop too, and so is
  // one from another module, `Pia.Mem.Box.drop<u16>`.
  llvm::StringRef itemName = sig.item ? llvm::StringRef(sig.item->text) : "";
  itemName.consume_front(sema::kStatefulPrefix); // an entered one (#1846)
  bool isDrop = itemName == "drop" || itemName.ends_with(".drop");
  dropping_ = isDrop && writtenParams(sig) == 1 ? sig.params[0].type : Type();
  // `= extern "symbol"`: a C function (#55).
  std::string foreign;
  bool isExtern = externSymbol(bodyNode, foreign);
  // It keeps the visibility of any function: a module's foreign rows,
  // such as Pia.Sys.Posix's, are called through its interface, so
  // importers must link to them (ADR 0057).
  if (isExtern) {
    fn->setAttr("pia.extern", b_.getStringAttr(foreign));
  }
  // A function reference C gives Pia is trusted to meet its arrow, and
  // one Pia gives C is trusted to be called only as its arrow requires
  // (ADR 0071, step 3); the trust report lists each.
  {
    bool fromC = abiC_.count(sig.name) && exports_.count(sig.name);
    llvm::SmallVector<mlir::Attribute> trusted;
    auto say = [&](const std::string &what) {
      trusted.push_back(b_.getStringAttr(what));
    };
    for (const sema::Param &p : sig.params) {
      if (!holdsReference(p.type))
        continue;
      if (isExtern)
        say(cat("that C calls the function reference passed as '", p.name,
                "' to '", sig.name, "' only as ", typeName(p.type),
                " requires"));
      if (isExtern && (sema::hasModifier(p.modifiers, "inout") ||
                       sema::hasModifier(p.modifiers, "out")))
        say(cat("that the function reference '", sig.name, "' writes to '",
                p.name, "' meets ", typeName(p.type)));
      else if (!isExtern && fromC)
        say(cat("that the function reference C passes as '", p.name, "' to '",
                sig.name, "' meets ", typeName(p.type)));
    }
    if (isExtern && sig.result && holdsReference(sig.result))
      say(cat("that the function reference '", sig.name, "' returns meets ",
              typeName(sig.result)));
    if (!trusted.empty())
      fn->setAttr("pia.trusted_references", b_.getArrayAttr(trusted));
  }
  // The buffer it lends is `out`, unwritten: a caller finds every
  // element of it empty (ADR 0048, section 6).
  if (sema::hasModifier(sig.lentModifiers, "out"))
    fn->setAttr("pia.out_result", b_.getUnitAttr());
  // A box's call by name, which the verifier picks where it proves the
  // box's type, and the box_dispatch lint names where it cannot.
  if (sig.item && hasFlag(*sig.item, "box_direct"))
    fn->setAttr("pia.box_direct", b_.getUnitAttr());
  // A box's thunk whose receiver is `inout` (a view's `step`): its entry
  // writes the object back into the box's line (ADR 0105, views as
  // boxes).
  if (sig.item && hasFlag(*sig.item, "box_inout"))
    fn->setAttr("pia.box_inout", b_.getUnitAttr());
  // The lints its return type's `@allow` turns off, for the lints that
  // run after IRGen (box_dispatch).
  if (sig.item && sig.item->kids.size() > 1 &&
      sig.item->kids[1]->kind == NodeKind::RetAnnot &&
      sig.item->kids[1]->kids.size() > 1) {
    llvm::SmallVector<mlir::Attribute> allowed;
    for (const syntax::NodePtr &a : sig.item->kids[1]->kids[1]->kids)
      if (a->text == "allow")
        for (const syntax::NodePtr &k : a->kids)
          allowed.push_back(b_.getStringAttr(k->text));
    if (!allowed.empty())
      fn->setAttr("pia.allow", b_.getArrayAttr(allowed));
  }
  // A `moved` parameter with a `drop` is dropped at the end of the body
  // unless it is consumed first.
  const Node *bodyPtr = &bodyNode;
  // `with_arena n (let (a) => body)` is a `let` of a fresh arena (#70).
  if (usesArenas_ && !isSpec && !ghost_ && !isExtern &&
      mentions(bodyNode, "with_arena") && overloadSet("with_arena").empty()) {
    syntax::NodePtr copy = syntax::clone(bodyNode);
    desugarArenas(copy);
    bodyPtr = keep(std::move(copy));
  }
  if (!isSpec && !ghost_ && !isExtern)
    for (const sema::Param &p : sig.params)
      if (sema::hasModifier(p.modifiers, "moved"))
        if (BindingPtr b = lookup(p.name); b && needsDrop(b)) {
          const Node &d = dropNode(b, p.loc);
          bodyPtr = keep(withCleanup(*bodyPtr, d));
          frames_.back().defers.push_back(&d);
        }
  if (!isSpec)
    addTails(*bodyPtr);
  if (!isSpec && !ghost_ && !isExtern && !takeLentParams(item))
    return;
  if (variadic_ && !isExtern) {
    fail(*variadicNode_, "@variadic is only for a foreign declaration, "
                         "'= extern \"symbol\"'");
    return;
  }
  if (stackNode_ && !isExtern) {
    fail(*stackNode_, "@stack is only for a foreign declaration, '= extern "
                      "\"symbol\"'; a Pia function states 'costs stack <= "
                      "...', which is proved (ADR 0119)");
    return;
  }
  if (stackNode_)
    fn->setAttr("pia.stack_extern", b_.getI64IntegerAttr(stack_));
  if (frameNode_ && (isExtern || isSpec || ghost_)) {
    fail(*frameNode_,
         isExtern ? "@frame is for a Pia function, whose frame this compiler "
                    "lays out; a C function states all the stack it uses, "
                    "as in @stack(256)"
                  : "@frame is only for a function that is compiled; this "
                    "one is specification");
    return;
  }
  if (frameNode_) {
    fn->setAttr("pia.stack_frame",
                b_.getI64IntegerAttr(int64_t(*frameBytes(*frameNode_))));
    fn->setAttr("pia.stack_frame_where", mlir::LocationAttr(loc(*frameNode_)));
  }
  if (lower_ && !markLowering(*lower_, sig, fn, isExtern))
    return;
  if (collective_ && !markCollective(*collective_, sig, fn, isExtern))
    return;
  // A spec function or lemma may take one too: it only describes, so a
  // collective's contract can say what it computes over its gathered
  // array, such as a sum's exact total (ADR 0086, amended).
  if (hasRange && !collective_ && !isSpec && !isLemma) {
    fail(item, "a range parameter is for a collective, which gets the "
               "range of the spread that calls it, or for a spec function "
               "or lemma that describes one (ADR 0086)");
    return;
  }
  if (deref_ && !isExtern) {
    fail(*deref_, "@deref is only for a foreign declaration, "
                  "'= extern \"symbol\"'");
    return;
  }
  if (threadsafe_ && (isSpec || isLemma)) {
    fail(*threadsafe_, "@threadsafe is for a function that runs, which a spec "
                       "function and a lemma do not");
    return;
  }
  if (blocking_ && !isExtern) {
    fail(*blocking_, "@blocking is only for a foreign declaration, "
                     "'= extern \"symbol\"': piac finds which Pia functions "
                     "reach one");
    return;
  }
  if (blocking_)
    fn->setAttr("pia.blocking", b_.getUnitAttr());
  if (acquires_ &&
      (isExtern || isSpec || isLemma || fn->hasAttr("pia.suspends"))) {
    fail(*acquires_, "@acquires is for a Pia function that takes a lock and "
                     "gives it back, without waiting between the two");
    return;
  }
  if (acquires_) {
    std::optional<std::optional<unsigned>> level = acquiredLevel(*acquires_);
    if (!level)
      return;
    if (*level)
      fn->setAttr("pia.acquires", b_.getI32IntegerAttr(**level));
  }
  if (serial_ && !isExtern) {
    fail(*serial_, "@serial is only for a foreign declaration, "
                   "'= extern \"symbol\"': Pia code takes a lock of "
                   "Pia.Sync");
    return;
  }
  if (serial_ && threadsafe_) {
    fail(*serial_, "@serial takes a lock around each call, and @threadsafe "
                   "says that calls need none: write one of them");
    return;
  }
  if (serial_ && length_) {
    fail(*serial_, "@serial cannot go with @length: the slice would be read "
                   "after the lock is given back, while another call may "
                   "change what C keeps there");
    return;
  }
  if (serial_)
    fn->setAttr("pia.serial", b_.getUnitAttr());
  if (threadsafe_)
    fn->setAttr("pia.threadsafe", b_.getUnitAttr());
  // A module's state is a parameter too, which its caller does not write.
  const sema::ModuleState *states = options_.moduleState;
  auto isGiven = [&](const sema::Param &p) {
    return !p.isStatic && !(states && states->states.contains(p.name));
  };
  if (anyOrder_ && (isSpec || isLemma || isExtern || !isBool(sig.result) ||
                    llvm::any_of(sig.params, isGiven))) {
    fail(*anyOrder_, "@anyorder is for a function that takes () and returns "
                     "bool: 'piac --test' runs it in every order its threads "
                     "could take, and it must be true in each");
    return;
  }
  if (isExtern && !threadsafe_ && !serial_ && !isSpec && !isLemma)
    fn->setAttr("pia.one_task", b_.getUnitAttr());
  if (length_ && !isExtern) {
    fail(*length_, "@length is only for a foreign declaration, "
                   "'= extern \"symbol\"'");
    return;
  }
  // A generator's frame keeps what it yielded last, and each walk reads
  // it from there, so it is no one's to move or to drop. A task ends once,
  // and gives what it returned to who takes the outcome.
  if (!isSpec && hasFlag(item, irgen::kFrameFunction) &&
      !hasFlag(item, "task_outcome") && sig.result &&
      (isLinear(sig.result) || hasDrop(sig.result))) {
    fail(item, cat("a generator cannot yield '", typeName(sig.result),
                   "', which has one owner: its frame keeps each value until "
                   "the next step, and may be copied; yield what the walk "
                   "needs to make one"));
    return;
  }
  // A function with `@owns(buf, owner, b)` checks every access to `buf`
  // as a spread iteration `b` would (ADR 0060).
  if (!owns_.empty() && !footprintScope(item))
    return;
  if ((!enters && !bindStates(item)) || !bindInstances(item, entryInstances))
    return;
  lambdaSides(sig);
  // The launch's own functions move each state with a drop out of its
  // global once, at exit, as `drop s.[0]` (ADR 0033).
  llvm::SaveAndRestore<bool> launch(
      launchItem_, llvm::StringRef(item.flags).starts_with("module_init"));
  BoxOp box = boxOp(item);
  // Memory from a region that no one else holds (#1967).
  llvm::SaveAndRestore<const sema::FuncSig *> freshResult(
      freshResult_,
      !isSpec && !ghost_ && !isExtern && lendsFresh(sig) ? &sig : nullptr);
  lentOut_.clear();
  lentInParts_.clear();
  givenBack_.clear();
  // Slices its caller may write (#2074, #2077).
  llvm::SaveAndRestore<const sema::FuncSig *> handsOut(
      handsOut_,
      !isSpec && !ghost_ && !isExtern && sig.result && holdsSlice(sig.result)
          ? &sig
          : nullptr);
  lentToWrite_.clear();
  borrowedFrom_.clear();
  whenGenerated_.clear();
  kept_.clear();
  readings_.clear();
  returned_.clear();
  R body = closureUnpacks_.count(sig.name)
               ? genClosureUnpack(bodyNode, sig, entry)
           : closureStores_.count(sig.name) ? genClosureStore(bodyNode, entry)
           : envReferences_.count(sig.name)
               ? genEnvReferenceCall(bodyNode, sig, entry)
           : box.kind != BoxOp::None ? genBoxOp(bodyNode, box, sig, entry)
           : generatorOf(item) ? genGeneratorOp(bodyNode, item, sig, entry)
           : isExtern          ? genForeign(bodyNode, foreign, sig, entry)
           : isSpec            ? genSpecBody(bodyNode, sig.result)
                               : genExpr(*bodyPtr, sig.result);
  // A function with a footprint keeps to it however it reaches its
  // buffers (#1688).
  if (body && spread_ && spread_->footprint &&
      !checkSpreadAccesses(bodyNode, *entry->getParent(), nullptr))
    return;
  spread_.reset();
  if (!body || !checkTaskCells(bodyNode, *entry->getParent()))
    return;
  bool apart = !isSpec && !ghost_ && !launchItem_;
  std::function<void()> askedAtEnd;
  if (!runWhenGenerated() ||
      !checkMemory(bodyNode,
                   mlir::cast<mlir::func::FuncOp>(entry->getParentOp()), sig,
                   body->value, apart, askedAtEnd) ||
      (apart && !checkLeftRecords(bodyNode, sig)))
    return;
  if (!isSpec && !ghost_) {
    // A slice of a local array's storage stored in what the caller
    // passed would point into this frame once it returns (#960).
    for (const sema::Param &p : sig.params) {
      if (!sema::hasModifier(p.modifiers, "inout") &&
          !sema::hasModifier(p.modifiers, "out"))
        continue;
      BindingPtr b = lookup(p.name);
      if (!b)
        continue;
      bool state = p.isStatic || (options_.moduleState &&
                                  options_.moduleState->states.count(p.name));
      if (b->isSequence)
        for (const BindingPtr &l : lendersBehind(b->lenders))
          if (l->frame && l != b) {
            fail(bodyNode,
                 cat("this generator yields a slice of '", l->name,
                     "', which ends when the generator is left; yield a "
                     "slice of a parameter, or the elements themselves"));
            return;
          }
      for (const BindingPtr &l : b->lenders) {
        if (l == b)
          continue;
        // What a caller lent may end once this returns, so only a loan
        // that says it is from `program` stays (#1941).
        if (const BindingPtr x =
                state && !l->frame ? endsEarly({l}) : nullptr) {
          fail(
              bodyNode,
              cat("'", name, "' stores in the state '", b->name,
                  "' a value borrowed from ", spellLender(x),
                  ", which may end before the program does; a state holds only "
                  "loans from 'program', which outlives every call (ADR 0120)",
                  sayProgram(x)));
          return;
        }
        if (!l->frame)
          continue;
        if (l->temporary) {
          fail(bodyNode, cat("'", name, "' stores in '", b->name,
                             "' a view of an array made in this call, whose "
                             "storage ends with it; write into a buffer the "
                             "caller passes instead"));
          return;
        }
        if (state) {
          std::string m = cat("'", name);
          m.append("' stores in the state '")
              .append(b->name)
              .append("' a value borrowed from '")
              .append(l->name)
              .append("', which ends with '")
              .append(name)
              .append("'; a state holds only loans from 'program', which "
                      "outlives every call (ADR 0120)");
          fail(bodyNode, m);
          return;
        }
        fail(bodyNode, cat("'", name, "' stores in '", b->name,
                           "' a value borrowed from '", l->name,
                           "', which ends with '", name, "'; '", b->name,
                           (p.regions.empty()
                                ? "' outlives it"
                                : cat("' may hold only loans from its region '",
                                      p.regions[0], "'"))));
        return;
      }
    }
    for (const sema::Param &p : sig.params) {
      if (!keepsLoans(p))
        continue;
      BindingPtr b = lookup(p.name);
      if (!b)
        continue;
      for (const BindingPtr &l : b->lenders) {
        // A field written back into its own record, such as an
        // allocator's heap after an inout call on `m.bytes`, is lent
        // from that record, which it cannot outlive.
        if (l == b || l->kept || l->shared || l == b->selfLoan)
          continue;
        // Bytes that this function may give away do not end with it (ADR
        // 0148).
        if (l->mayGive)
          continue;
        // What `program` lends may stay anywhere.
        if (l->region && l->regionOf.empty() && l->name == "program")
          continue;
        // The frame is lent from what the generator's items are.
        if (b->isSequence && lentByParams(l))
          continue;
        if (l->region && !l->regionOf.empty() && l->regionOf != p.name) {
          fail(bodyNode, cat("'", name, "' stores in '", b->name,
                             "' a value borrowed from what '", l->regionOf,
                             "' borrows from; give both "
                             "one region, as in '(r : region)', with ",
                             "the region in both their types"));
          return;
        }
        if (l->region && l->regionOf.empty() &&
            !llvm::is_contained(p.regions, l->name)) {
          fail(bodyNode, cat("'", name, "' stores in '", b->name,
                             "' a value borrowed from the region '", l->name,
                             "', which its type does not "
                             "mention"));
          return;
        }
        if (!l->region && p.lender.empty() && !p.regions.empty()) {
          // A read-only parameter's loan is its caller's, which may end
          // before the region's does (#1456).
          fail(bodyNode,
               cat("'", name, "' stores in '", b->name,
                   "' a value borrowed from '", l->name,
                   (l->selfLent
                        ? cat("', which may end before '", b->name, "' does")
                        : cat("', which ends with '", name, "'")),
                   "; '", b->name,
                   "' may hold only loans from its "
                   "region '",
                   p.regions[0], "'",
                   (l->selfLent ? cat("; if '", l->name,
                                      "' is in it, say so, "
                                      "as in '(",
                                      l->name, " : borrowed(", p.regions[0],
                                      ") ", typeName(l->type), ")'")
                                : std::string())));
          return;
        }
        // A moved parameter ends here: only what it borrows may stay.
        if (!l->region && !l->selfLent && l->name == p.lender &&
            llvm::any_of(sig.params, [&](const sema::Param &q) {
              return q.name == p.lender &&
                     sema::hasModifier(q.modifiers, "moved");
            })) {
          fail(bodyNode,
               cat("'", name, "' stores in '", b->name,
                   "' a value borrowed from '", l->name,
                   "', which is moved into it and ends there; '", b->name,
                   "' may keep only what '", l->name, "' borrows"));
          return;
        }
        if (!l->region && l->name != p.lender) {
          fail(bodyNode,
               cat("'", name, "' stores a value borrowed from '", l->name,
                   "' in '", b->name,
                   "'; say so "
                   "in its parameter, as in '(",
                   b->name, " : borrowed(", l->name, ")",
                   withoutBorrowed(p.modifiers), " ", typeName(b->type), ")'"));
          return;
        }
      }
    }
    // An array where the result is a slice: the caller views its storage.
    Lenders lent = lendersOf(*bodyPtr);
    if (mlir::isa_and_nonnull<SliceType>(sig.result) &&
        mlir::isa<ArrayType>(body->type))
      arrayLenders(*bodyPtr, body->value, lent);
    for (const BindingPtr &l : lent) {
      if (l->atAddress) {
        fail(bodyNode,
             cat("'", name, "' returns a view of the bytes at '", l->name,
                 "', which are its caller's again after the call"));
        return;
      }
      if (l->temporary) {
        fail(bodyNode, cat("'", name,
                           "' returns a view of an array made in this call, "
                           "whose storage ends with it; return the array "
                           "itself, or write into a buffer the caller "
                           "passes"));
        return;
      }
      // Module state outlives every call (ADR 0120, section 3): what a
      // static lends, such as a lease from a heap it holds, may leave.
      if (l->shared ||
          (l->region && l->regionOf.empty() && l->name == "program"))
        continue;
      // A result read from a parameter needs no `borrowed`: each caller
      // lends it what that argument borrows (#1465). One that names a
      // lender holds only that loan at each caller, so it may view
      // nothing else (#1763).
      if (l->kept || (l->selfLent && sig.resultLender.empty() &&
                      sig.resultRegions.empty()))
        continue;
      if (l->selfLent && l->name != sig.resultLender &&
          !llvm::is_contained(sig.moreLenders, l->name)) {
        std::string m = cat("'", name, "' returns a value borrowed from '",
                            l->name, "', and its result type says ");
        fail(bodyNode,
             sig.resultLender.empty()
                 ? cat(m, "'borrowed(", sig.resultRegions[0], ")'; if '",
                       l->name, "' is in that region, say so, as in '(",
                       l->name, " : borrowed(", sig.resultRegions[0], ") ",
                       typeName(l->type), ")'")
                 : cat(m, "'borrowed(", sig.resultLender,
                       ")'; leave that out if the result may view either, "
                       "and each caller keeps both lent"));
        return;
      }
      // What the lender itself borrows outlives the loan of it.
      if (l->region && !l->regionOf.empty() && l->regionOf == sig.resultLender)
        continue;
      // So does a result whose type hides its loans: with no `borrowed`, it
      // holds what every argument lends at each caller (#2129).
      if (l->region && !l->regionOf.empty() && sig.resultLender.empty() &&
          sig.resultRegions.empty() && hidesLoans(sig.result) &&
          viewsOnlyProgram(sig.result))
        continue;
      if (l->region && !l->regionOf.empty()) {
        fail(bodyNode, cat("'", name, "' returns a value borrowed from what '",
                           l->regionOf, "' borrows from; give '", l->regionOf,
                           "' a region, as in '(r : region)' "
                           "and a type that mentions it, and say so in the "
                           "result type, as in ': borrowed(r) ",
                           typeName(body->type), "'"));
        return;
      }
      // `: borrowed(m) [v]` of a view into `m`'s buffers from the region
      // `r`: the loan is narrowed to `m`, which lives within `r`, so a
      // call that may move `m`'s buffers ends it.
      if (l->region && l->regionOf.empty() && !sig.resultLender.empty() &&
          llvm::any_of(sig.params, [&](const sema::Param &p) {
            return p.name == sig.resultLender &&
                   llvm::is_contained(p.regions, l->name);
          }))
        continue;
      if (l->region && !llvm::is_contained(sig.resultRegions, l->name)) {
        fail(bodyNode, cat("'", name,
                           "' returns a value borrowed from the "
                           "region '",
                           l->name,
                           "'; say so in its result "
                           "type, as in ': borrowed(",
                           l->name, ") ", typeName(body->type), "'"));
        return;
      }
      if (!l->region && !l->selfLent && sig.lenderMoved &&
          l->name == sig.resultLender) {
        fail(bodyNode,
             cat("'", name, "' returns a value borrowed from '", l->name,
                 "', which is moved into it and ends there; its result may "
                 "borrow only what '",
                 l->name, "' borrows, or take '", l->name, "' 'borrowed'"));
        return;
      }
      if (!l->region && l->name != sig.resultLender &&
          !llvm::is_contained(sig.moreLenders, l->name)) {
        fail(bodyNode,
             cat("'", name, "' returns a value borrowed from '", l->name,
                 "'; say so in its result type, as in "
                 "': borrowed(",
                 l->name, ") ", typeName(body->type), "'"));
        return;
      }
    }
  }
  if (!isSpec && !ghost_) {
    bool owned = true;
    for (const sema::Param &p : sig.params) {
      BindingPtr b = lookup(p.name);
      if (!b)
        continue;
      if (sema::hasModifier(p.modifiers, "moved")) {
        // What makes a task moves what it is given into the frame.
        owned &= hasFlag(item, "task_start") || consumed(b, p.loc);
      } else if (auto m = moved_.find(b);
                 m != moved_.end() && m->second.unset) {
        diags_.error(m->second.at,
                     cat("'", p.name,
                         "' is 'out', so it must be assigned before every "
                         "exit",
                         (m->second.maybe ? "; it is assigned on only some "
                                            "paths"
                                          : "")));
        owned = false;
      } else if (m != moved_.end()) {
        diags_.error(m->second.at,
                     cat("'", p.name,
                         "' is borrowed by this function, so it "
                         "cannot be consumed here; take it as 'moved'"));
        owned = false;
      } else if (!sema::hasModifier(p.modifiers, "inout"))
        for (auto it = parts_.lower_bound({b.get(), ""});
             it != parts_.end() && it->first.first == b.get(); ++it)
          if (auto m = moved_.find(it->second); m != moved_.end()) {
            // The caller still owns the field, so a move out of it
            // would leave it in both (#1225).
            diags_.error(m->second.at,
                         cat("'", it->second->name, "' is ", m->second.what,
                             ", but '", p.name,
                             "' is borrowed by this function, which "
                             "leaves the field in both; borrow '",
                             it->second->name, "', or take '", p.name,
                             "' as 'moved'"));
            owned = false;
            break;
          }
      if (sema::hasModifier(p.modifiers, "inout"))
        for (auto it = parts_.lower_bound({b.get(), ""});
             it != parts_.end() && it->first.first == b.get(); ++it)
          if (auto m = moved_.find(it->second); m != moved_.end()) {
            diags_.error(m->second.at,
                         cat("'", it->second->name, "' is taken out of '",
                             p.name, "', which is 'inout', so '", p.name,
                             "' must be assigned whole before every exit"));
            owned = false;
            break;
          }
    }
    // An owning element read as a value out of a buffer this function
    // cannot write would leave the box in both places.
    for (const auto &[node, at] : copiedOut_) {
      diags_.error(at, "this moves an element that owns its slices out "
                       "of a buffer that cannot be written, which would "
                       "leave it in both; borrow it, as in a field read, "
                       "or take the buffer as 'inout'");
      owned = false;
    }
    // A @linear element, or one with a drop, read as a value out of a
    // buffer this function cannot write would stay in its slot as well:
    // two reads, two consumers (#1210).
    for (const auto &[node, what] : lentMoves_) {
      diags_.error(what.first,
                   cat("this moves ", what.second,
                       " out, but the field holds a loan of a value its "
                       "record does not own (ADR 0105); read it, or pass "
                       "it to a 'borrowed' parameter, instead"));
      owned = false;
    }
    for (const auto &[node, what] : copiedOwner_) {
      diags_.error(what.first,
                   cat("this moves an element of the type ",
                       typeName(what.second),
                       ", which is @linear or has a 'drop', out of a "
                       "buffer that cannot be written, which would leave "
                       "it in both; borrow it, as in a field read or a "
                       "'borrowed' argument, or take the buffer as "
                       "'inout'"));
      owned = false;
    }
    if (!owned)
      return;
  }
  Type result = sig.result;
  if (!result) {
    result = body->type;
    // A `?` in `main` settled what the rest of it must return.
    if (Type raised = frames_.back().result; raised && raised != result) {
      fail(item,
           cat("a '?' in 'main' passes its error on as a ", typeName(raised),
               ", but 'main' ends with a value of type ", typeName(result),
               "; write its type, 'let main () : ", typeName(raised),
               "', and end it with 'Ok'"));
      return;
    }
    sig.result = result;
    if (sig.name == "main" && abiC_.count(sig.name))
      checkExitStatus(sig);
    if (!settleViewResult(sig, bodyNode))
      return;
    fn.setType(b_.getFunctionType(argTypes, resultTypes(result)));
  }
  if (isSpec && isUnit(result)) {
    fail(item, "a spec function must return a value");
    return;
  }
  if (isLemma && !isUnit(result)) {
    fail(item, "a lemma returns unit: what it proves goes in 'ensures'");
    return;
  }
  llvm::SmallVector<Value> rets;
  if (!isUnit(result)) {
    if (isUnit(body->type)) {
      fail(bodyNode, cat("'", name, "' returns ", typeName(result),
                         ", but its body has type unit"));
      return;
    }
    R v = coerce(*body, result, bodyNode);
    if (!v)
      return;
    rets.push_back(v->value);
  } else if (!isUnit(body->type)) {
    fail(bodyNode, cat("'", name, "' returns unit, but its body has type ",
                       typeName(body->type)));
    return;
  }

  bool hasResult = !rets.empty();
  // A threaded parameter's final value goes back to the caller.
  for (size_t i : threaded(sig))
    rets.push_back(lookup(sig.params[i].name)->value);
  pushScope();
  if (hasResult)
    bind("result", rets[0], result, false);
  else if (isUnit(result))
    bind("result", Value(), result, false);
  // So does a result: the function proves its fields' refinements.
  if (hasResult && !refine(rets[0], result, true))
    return;
  // And so does each out or inout parameter it hands back, or a body
  // could break a record's invariant through one (ADR 0074, step 1).
  {
    size_t k = hasResult ? 1 : 0;
    for (size_t i : threaded(sig))
      if (!refine(rets[k++], sig.params[i].type, true))
        return;
  }
  // And full again when it returns.
  holdInLoops(fn, item, sig);
  for (size_t i : heldStates(sig))
    create<contract::EnsuresOp>(
        loc(item), stateHeld(item, fn.getBody().front().getArgument(i)));
  for (const syntax::NodePtr &c : contracts.kids) {
    if (c->kind != NodeKind::Ensures)
      continue;
    // `pia_test_kept p`: a clause the harness needs of what it built, to
    // give it back, so it is proved and not checked by running.
    const Node &clause = *c->kids[0];
    bool kept = !options_.checked.empty() && clause.kind == NodeKind::Apply &&
                clause.kids.size() == 2 &&
                clause.kids[0]->text == "pia_test_kept";
    bool runs = !kept && c->flags != sema::kStateClauseFlag &&
                (llvm::is_contained(options_.entryPoints, name) ||
                 llvm::is_contained(options_.checked, name));
    const Node &said = kept ? *clause.kids[1] : clause;
    size_t errors = diags_.count();
    R p = genPredicate(runs ? said : asGiven(said, sig));
    if (!p) {
      // A field that `@changes` leaves out (ADR 0144, section 2), whose
      // claim begins with its name.
      if (clause.flags == kSameValue && !c->text.empty()) {
        diags_.truncate(errors);
        fail(*c, cat("'@changes' leaves out ",
                     llvm::StringRef(c->text).split(" is as").first,
                     ", whose type has no equality, so nothing can show that "
                     "it is as it was; name it too"));
      }
      return;
    }
    // The caller of a run case checks its ensures by running (ADR 0101,
    // section 3).
    if (runs) {
      create<contract::CheckOp>(loc(*c), p->value);
      continue;
    }
    auto e = create<contract::EnsuresOp>(loc(*c), p->value);
    // That the function implements a theory's (ADR 0102, section 5).
    if (!c->text.empty())
      e->setAttr("pia.claim", b_.getStringAttr(c->text));
  }
  if (askedAtEnd)
    askedAtEnd();
  // A bound with `old` is read here, where the parameters hold their
  // final values, as an ensures is.
  for (Counter &k : costs_)
    if (k.atExit) {
      R e = genBound(*k.clause->kids[0], k.clause->text);
      if (!e)
        return;
      k.bound = e->value;
    }
  popScope();
  for (const Counter &k : costs_)
    genCostGoal(k);
  // The locks that a wrapper took (bindStates), the last one first.
  auto held = fn.getOps<StateLockOp>();
  llvm::SmallVector<StateLockOp> locks(held.begin(), held.end());
  for (StateLockOp lock : llvm::reverse(locks))
    create<StateLockOp>(l, lock.getSymbolAttr(), b_.getUnitAttr());
  create<mlir::func::ReturnOp>(l, rets);
  // What is forgotten depends on what is read later, and its contract is.
  if (!isSpec && !ghost_ && !forgetOtherNames(bodyNode, sig, fn))
    return;
  if (!debugSets_.empty())
    fn->setLoc(
        mlir::FusedLoc::get(&ctx_, {fn.getLoc()}, b_.getArrayAttr(debugSets_)));
}

// A state that a loop's body takes out of its slot, or calls a function that
// does, is in its slot whenever the body starts: nothing else could say so
// (#2061). A loop that leaves the state alone may run while it is out.
// prepareStatics says the same of the statics a function only reaches.
void Gen::holdInLoops(mlir::func::FuncOp fn, const Node &item,
                      const sema::FuncSig &sig) {
  const std::vector<std::string> taken = sema::statesTaken(item);
  for (size_t i : heldStates(sig)) {
    if (!llvm::is_contained(taken, sig.params[i].name))
      continue;
    Value state = fn.getBody().front().getArgument(i);
    auto uses = [&](mlir::Operation *op) {
      if (auto s = mlir::dyn_cast<StoreOp>(op))
        return s.getBuffer() == state &&
               (s->hasAttr("pia.moved_out") || s->hasAttr("pia.fills"));
      auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
      if (!call || !llvm::is_contained(call.getOperands(), state))
        return false;
      auto callee = module_.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
      return !callee || !callee->hasAttr(PiaDialect::getSpecAttrName());
    };
    fn.walk([&](mlir::Operation *loop) {
      Block *start = nullptr;
      if (auto f = mlir::dyn_cast<mlir::scf::ForOp>(loop))
        start = f.getBody();
      else if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(loop))
        start = w.getBeforeBody();
      if (!start || !loop->walk([&](mlir::Operation *op) {
                           return uses(op) ? mlir::WalkResult::interrupt()
                                           : mlir::WalkResult::advance();
                         })
                         .wasInterrupted())
        return;
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToStart(start);
      create<contract::InvariantOp>(loop->getLoc(), stateHeld(item, state));
    });
  }
}

// A function imported from another module's interface (ADR 0039): the
// interface's `requires`, a result the verifier knows nothing more about,
// and the interface's `ensures` about it. Callers are checked against
// that contract, as against any callee's; the function itself is not
// verified here, since its module proves it meets the interface.
void Gen::genImport(const Node &item, const sema::FuncSig &sig,
                    mlir::func::FuncOp fn) {
  std::string from;
  llvm::SmallVector<llvm::StringRef> words;
  llvm::StringRef(item.flags).split(words, ' ', -1, false);
  bool trusted = false;
  for (llvm::StringRef w : words) {
    if (w.consume_front("from:"))
      from = w.str();
    // Its interface marks its contract `@trusted` (ADR 0098, section 5).
    trusted |= w == "trusted";
    if (w == "one_task")
      fn->setAttr("pia.one_task", b_.getUnitAttr());
    if (w == "blocking")
      fn->setAttr("pia.blocking", b_.getUnitAttr());
    if (w == "impure")
      fn->setAttr("pia.impure", b_.getUnitAttr());
  }
  fn->setAttr(PiaDialect::getImportAttrName(), b_.getStringAttr(from));
  if (trusted)
    fn->setAttr("pia.trusted_contract", b_.getUnitAttr());
  if (saysReenters(&item))
    fn->setAttr("pia.reenters", b_.getUnitAttr());
  if (const Node *a = resultAttr(&item, "acquires"))
    if (auto level = acquiredLevel(*a); level && *level)
      fn->setAttr("pia.acquires", b_.getI32IntegerAttr(**level));
  for (const char *mark : {"changes", "reads"})
    if (const Node *said = resultAttr(&item, mark)) {
      llvm::SmallVector<llvm::StringRef> names;
      for (const syntax::NodePtr &a : said->kids)
        names.push_back(llvm::StringRef(a->text).trim('"'));
      fn->setAttr(cat("pia.", mark), b_.getStrArrayAttr(names));
    }
  fn.setPrivate();
  const Node &contracts = *item.kids[2];
  // Its own object was checked against the number (ADR 0119).
  if (const Node *c = costClause(sig, "stack")) {
    auto lit = isLiteral(*c->kids[0]) ? sema::parseIntLiteral(c->kids[0]->text)
                                      : std::nullopt;
    if (lit && lit->value.getActiveBits() <= 63)
      fn->setAttr("pia.stack_limit",
                  b_.getI64IntegerAttr(int64_t(lit->value.getZExtValue())));
    else
      fn->setAttr("pia.stack_bound", b_.getUnitAttr());
  }
  for (const syntax::NodePtr &c : contracts.kids) {
    if (c->kind == NodeKind::Tells && !genTells(*c))
      return;
    if (c->kind != NodeKind::Requires)
      continue;
    R p = genPredicate(*c->kids[0]);
    if (!p)
      return;
    create<contract::RequiresOp>(loc(*c), p->value);
  }
  if (!sayLentParams(item))
    return;
  llvm::SmallVector<Value> rets;
  pushScope();
  if (sig.result && !isUnit(sig.result)) {
    Value r = create<ArbitraryOp>(loc(item), sig.result).getResult();
    rets.push_back(r);
    bind("result", r, sig.result, false);
  } else if (sig.result) {
    bind("result", Value(), sig.result, false);
  }
  // A threaded parameter's final value is unknown but for the `ensures`.
  for (size_t i : threaded(sig)) {
    Value v = create<ArbitraryOp>(loc(item), sig.params[i].type).getResult();
    rets.push_back(v);
    if (BindingPtr b = lookup(sig.params[i].name))
      b->value = v;
  }
  for (const syntax::NodePtr &c : contracts.kids) {
    if (c->kind != NodeKind::Ensures)
      continue;
    R p = genPredicate(asGiven(*c->kids[0], sig));
    if (!p)
      return;
    create<contract::EnsuresOp>(loc(*c), p->value);
  }
  // Its module proved the result's and each handed-back parameter's
  // record invariants (ADR 0074), as genFunction's `refine` says of a
  // function defined here; an importer's callers assume them too.
  {
    size_t k = 0;
    if (sig.result && !isUnit(sig.result) &&
        !refine(rets[k++], sig.result, true)) {
      popScope();
      return;
    }
    for (size_t i : threaded(sig))
      if (!refine(rets[k++], sig.params[i].type, true)) {
        popScope();
        return;
      }
  }
  popScope();
  create<mlir::func::ReturnOp>(loc(item), rets);
}

// `{ p : real where 0.0 <= p }`: a `requires` (or, for a result, an
// `ensures`) per refined field of `v`'s record type, and of the records
// in its fields, with the field's name standing for the field.
bool Gen::refined(Type t) {
  if (mlir::isa<RecType>(t))
    return holdsRefined(t);
  auto rec = mlir::dyn_cast<RecordType>(t);
  if (!rec)
    return false;
  if (types_.refinements(rec.getName().str()))
    return true;
  auto fields = rec.getFieldTypes();
  for (unsigned i = 0; i < fields.size(); ++i)
    if (fieldRefined(rec, i, [&] { return refined(fields[i]); }))
      return true;
  return false;
}

// Whether what recursive values say counts in the field `i` of `rec`: a spec
// field may hold one that no code made.
Gen::Recs Gen::recsIn(RecordType rec, unsigned i) const {
  return recs_ == Recs::spec && rec.isSpecField(i) ? Recs::all : recs_;
}

bool Gen::fieldRefined(RecordType rec, unsigned i,
                       llvm::function_ref<bool()> says) {
  llvm::SaveAndRestore recs(recs_, recsIn(rec, i));
  return says();
}

void Gen::noteArgRecords(Type t) {
  auto rec = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rec || !refined(rec) ||
      !argRecords_.insert(rec.getAsOpaquePointer()).second)
    return;
  for (Type ft : rec.getFieldTypes())
    noteArgRecords(ft);
}

// Marks the calls made since `before` as those of what a type argument
// says, which the generic's proof has none of (dischargedByGeneric).
void Gen::markArgCalls(mlir::Operation *before) {
  mlir::Block::iterator from = before ? std::next(before->getIterator())
                                      : b_.getInsertionBlock()->begin();
  for (mlir::Operation &op : llvm::make_range(from, b_.getInsertionPoint()))
    op.walk([&](mlir::func::CallOp c) {
      c->setAttr("pia.arg_invariant", b_.getUnitAttr());
    });
}

// A shape's extents as a constant `[usize; r]` (ADR 0074), so `len s`
// is its rank and `s.[i]` an extent.
std::pair<Value, Type> Gen::shapeConstant(Location l,
                                          llvm::ArrayRef<llvm::APInt> extents) {
  Type t = ArrayType::get(&ctx_, extents.size(), types_.usize());
  llvm::SmallVector<mlir::Attribute> values;
  for (const llvm::APInt &e : extents)
    values.push_back(
        b_.getIntegerAttr(b_.getIntegerType(kWidth), e.sextOrTrunc(kWidth)));
  Value c =
      create<ConstArrayOp>(l, t, b_.getArrayAttr(values), mlir::StringAttr());
  return {c, t};
}

// A variant's payload is there only when the tag names its constructor,
// so what its type says holds unless the value is `absent` (#1737): `Err 1`
// holds no `t` for the invariant of `result t u8`'s to be about. It is
// `tag <> k || inv`, which Z3 proves more cheaply than an implication.
bool Gen::refine(Value v, Type t, bool ensures, Value absent, bool loop,
                 llvm::SmallVectorImpl<Value> *facts) {
  auto says = [&](Type x) { return facts ? holdsRefined(x) : refined(x); };
  if (!says(t))
    return true;
  if (mlir::isa<RecType>(t)) {
    llvm::SmallVector<Value> holds;
    if (!typeFacts(v, t, holds, absent))
      return false;
    // The type's own text has no one place for it, so the function's name has.
    Location l = b_.getInsertionBlock()
                     ->getParent()
                     ->getParentOfType<mlir::func::FuncOp>()
                     .getLoc();
    for (Value p : holds) {
      mlir::Operation *said;
      if (loop)
        said = create<contract::InvariantOp>(l, p);
      else if (ensures)
        said = create<contract::EnsuresOp>(l, p);
      else
        said = create<contract::RequiresOp>(l, p);
      if (!loop && !ensures)
        said->setAttr("pia.invariant", b_.getUnitAttr());
      said->setAttr("pia.of_rec", b_.getUnitAttr());
    }
    return true;
  }
  auto rec = mlir::cast<RecordType>(t);
  const bool variant = types_.isVariant(rec);
  for (const auto &[i, name, ft] :
       llvm::enumerate(rec.getFieldNames(), rec.getFieldTypes())) {
    llvm::SaveAndRestore recs(recs_, recsIn(rec, i));
    if (says(ft)) {
      Location l = b_.getUnknownLoc();
      Value gone = absent;
      if (variant)
        if (const sema::Ctor *c = types_.ctorIn(name.getValue().str(), rec)) {
          Type tt = rec.getFieldTypes()[*rec.fieldIndex("tag")];
          Value tag = create<FieldOp>(l, tt, v, b_.getStringAttr("tag"));
          Value k = create<ConstantOp>(
              l, tt,
              b_.getIntegerAttr(b_.getIntegerType(kWidth),
                                llvm::APInt(kWidth, c->tag)));
          gone = cmp(l, CmpPredicate::ne, tag, k);
          if (absent)
            gone = create<mlir::arith::OrIOp>(l, absent, gone);
        }
      Value f = create<FieldOp>(l, ft, v, name);
      if (facts ? !typeFacts(f, ft, *facts, gone)
                : !refine(f, ft, ensures, gone, loop))
        return false;
    }
  }
  const auto *refs = types_.refinements(rec.getName().str());
  if (!refs || (onlyRecs_ && !inRec_))
    return true;
  for (const auto &[field, pred] : *refs) {
    Location l = loc(*pred);
    scopes_.emplace_back();
    // A field's refinement sees that field; the record's invariant (an
    // empty name, ADR 0074) sees them all.
    auto bindField = [&](llvm::StringRef name, Type ft) {
      Value f = create<FieldOp>(l, ft, v, b_.getStringAttr(name));
      auto binding = std::make_shared<Binding>();
      binding->name = name.str();
      binding->value = f;
      binding->type = ft;
      scopes_.back()[name.str()] = std::move(binding);
    };
    // An instance's value parameters are its constants: `n` in
    // `vec<u8, 4>`'s invariant is 4 (ADR 0074).
    if (const auto *values = types_.valueArgs(rec.getName().str()))
      for (const auto &[name, arg] : *values) {
        auto binding = std::make_shared<Binding>();
        binding->name = name;
        if (arg.isShape) {
          auto [value, type] = shapeConstant(l, arg.shape);
          binding->value = value;
          binding->type = type;
        } else {
          binding->value = create<ConstantOp>(
              l, arg.type,
              b_.getIntegerAttr(b_.getIntegerType(kWidth), arg.value));
          binding->type = arg.type;
        }
        scopes_.back()[name] = std::move(binding);
      }
    if (field.empty()) {
      for (auto [n, ft] : llvm::zip(rec.getFieldNames(), rec.getFieldTypes()))
        bindField(n.getValue(), ft);
    } else {
      auto index = rec.fieldIndex(field);
      if (!index) {
        scopes_.pop_back();
        continue;
      }
      bindField(field, rec.getFieldTypes()[*index]);
    }
    mlir::Block *block = b_.getInsertionBlock();
    mlir::Block::iterator here = b_.getInsertionPoint();
    mlir::Operation *before =
        here == block->begin() ? nullptr : &*std::prev(here);
    // Its type parameters are the instance's own arguments, not those that
    // the function around it gives the same names.
    const auto *types = types_.instanceTypes(rec.getName().str());
    if (types)
      types_.pushTypeScope(*types);
    R p = genPredicate(*pred);
    if (types)
      types_.popTypeScope();
    scopes_.pop_back();
    if (!p)
      return false;
    if (argRecords_.contains(rec.getAsOpaquePointer()))
      markArgCalls(before);
    if (absent)
      p->value = create<mlir::arith::OrIOp>(l, absent, p->value);
    if (facts) {
      facts->push_back(p->value);
    } else if (loop) {
      create<contract::InvariantOp>(l, p->value);
    } else if (ensures) {
      create<contract::EnsuresOp>(l, p->value);
    } else {
      // Marked, so a caller passing an element read from a buffer, which
      // holds only values of its type, assumes it (#1504).
      auto req = create<contract::RequiresOp>(l, p->value);
      req->setAttr("pia.invariant", b_.getUnitAttr());
    }
  }
  return true;
}

bool Gen::holdsRefined(Type t) {
  if (auto arr = mlir::dyn_cast<ArrayType>(t))
    return holdsRefined(arr.getElementType());
  if (auto slice = mlir::dyn_cast<SliceType>(t))
    return sliceFacts_ && holdsRefined(slice.getElementType());
  if (auto r = mlir::dyn_cast<RecType>(t))
    return recs_ == Recs::all &&
           llvm::any_of(types_.ctorsOf(r), [&](const sema::Ctor *c) {
             return c->payload && holdsRefined(c->payload);
           });
  auto rec = mlir::dyn_cast<RecordType>(t);
  return rec &&
         (refined(t) ||
          llvm::any_of(llvm::enumerate(rec.getFieldTypes()), [&](auto f) {
            return fieldRefined(rec, f.index(),
                                [&] { return holdsRefined(f.value()); });
          }));
}

// What `t` says of its value `v`, as predicates: a record's refinements and
// invariant, and those of each element of a buffer.
bool Gen::typeFacts(Value v, Type t, llvm::SmallVectorImpl<Value> &facts,
                    Value absent) {
  if (!holdsRefined(t))
    return true;
  // Of a recursive value, what its constructor's payload says.
  if (auto rec = mlir::dyn_cast<RecType>(t)) {
    Location l = b_.getUnknownLoc();
    llvm::SaveAndRestore inside(inRec_, true);
    auto ctors = types_.ctorsOf(rec);
    Type tt = IntType::get(&ctx_, llvm::APInt(kWidth, 0),
                           llvm::APInt(kWidth, ctors.size() - 1));
    for (const sema::Ctor *c : ctors) {
      if (!c->payload || !holdsRefined(c->payload))
        continue;
      Value k =
          create<ConstantOp>(l, tt,
                             b_.getIntegerAttr(b_.getIntegerType(kWidth),
                                               llvm::APInt(kWidth, c->tag)));
      Value gone = cmp(l, CmpPredicate::ne, create<RecTagOp>(l, tt, v), k);
      if (absent)
        gone = create<mlir::arith::OrIOp>(l, absent, gone);
      auto p = create<RecPayloadOp>(l, mlir::TypeRange{c->payload}, v,
                                    b_.getStringAttr(c->name));
      if (!typeFacts(p->getResult(0), c->payload, facts, gone))
        return false;
    }
    return true;
  }
  auto arr = mlir::dyn_cast<ArrayType>(t);
  auto slice = mlir::dyn_cast<SliceType>(t);
  if (!arr && !slice)
    return refine(v, t, false, absent, false, &facts);
  Location l = b_.getUnknownLoc();
  Type elem = arr ? arr.getElementType() : slice.getElementType();
  if (arr && arr.getLength() <= 16) {
    for (uint64_t i = 0; i < arr.getLength(); ++i) {
      Value at =
          create<mlir::arith::ConstantIndexOp>(l, static_cast<int64_t>(i));
      if (!typeFacts(create<LoadOp>(l, elem, v, at), elem, facts, absent))
        return false;
    }
    return true;
  }
  auto q = create<contract::ForallOp>(l, b_.getI1Type());
  OpBuilder::InsertionGuard guard(b_);
  Block *block = b_.createBlock(&q->getRegion(0), {}, {types_.usize()}, {l});
  Value i = block->getArgument(0);
  Value size =
      slice ? create<FromIndexOp>(l, types_.usize(),
                                  create<LenOp>(l, b_.getIndexType(), v))
                  .getResult()
            : create<ConstantOp>(
                  l, types_.usize(),
                  b_.getIntegerAttr(b_.getIntegerType(kWidth),
                                    llvm::APInt(kWidth, arr.getLength())))
                  .getResult();
  Value inBounds = cmp(l, CmpPredicate::lt, i, size);
  llvm::SmallVector<Value> each;
  ++quantifierDepth_;
  Value x = create<LoadOp>(l, elem, v, toIndex(l, i));
  bool ok = typeFacts(x, elem, each, absent);
  // A slot whose element was moved out keeps empty slices, which need not
  // meet what the element's type says.
  Value held = ok && slice && viewsStorage(elem) ? slotHeld(l, x) : Value();
  --quantifierDepth_;
  if (!ok)
    return false;
  if (each.empty()) {
    q->erase();
    return true;
  }
  Value all = allOf(l, each);
  if (held)
    all = implies(l, held, all);
  create<contract::YieldOp>(l, implies(l, inBounds, all));
  facts.push_back(q->getResult(0));
  return true;
}

// The elements whose loads make up `v`, whose type says something of them:
// `{ lo = xs.[0].lo; hi = 3 }` is made from `xs.[0]`.
static void loadsWithin(Value v, llvm::SetVector<Value> &loads) {
  llvm::SmallVector<Value> work{v};
  llvm::DenseSet<Value> seen;
  while (!work.empty()) {
    Value x = work.pop_back_val();
    if (!seen.insert(x).second)
      continue;
    mlir::Operation *op = x.getDefiningOp();
    if (!op || op->getNumRegions() != 0)
      continue;
    if (mlir::isa<LoadOp>(op)) {
      // One that was written through holds what was written (storePart).
      if (!op->hasAttr(PiaDialect::getInPlaceAttrName()))
        loads.insert(x);
      continue;
    }
    if (mlir::isa<mlir::func::CallOp>(op))
      continue; // its result's facts are the callee's
    work.append(op->operand_begin(), op->operand_end());
  }
}

// Whether a slot still held `v` when it was loaded: an element moved out left
// its slices empty (#2060). None where `v` has slices that no field reaches.
Value Gen::slotHeld(Location l, Value v) {
  Value some;
  if (mlir::isa<SliceType>(v.getType()))
    return cmp(l, CmpPredicate::ne,
               create<FromIndexOp>(l, types_.usize(),
                                   create<LenOp>(l, b_.getIndexType(), v)),
               counterConst(l, 0));
  if (auto rt = mlir::dyn_cast<RecordType>(v.getType()))
    for (auto [i, name] : llvm::enumerate(rt.getFieldNames())) {
      Type ft = rt.getFieldTypes()[i];
      if (rt.isSpecField(i) || !viewsStorage(ft))
        continue;
      Value one = slotHeld(
          l, create<FieldOp>(l, ft, v, mlir::cast<mlir::StringAttr>(name)));
      if (one)
        some =
            some ? create<mlir::arith::OrIOp>(l, some, one).getResult() : one;
    }
  return some;
}

// A goal that `v`, about to be kept in a buffer or by a constructor, is a
// value of `t`: what the `where` of its record says holds, and that of each
// record in it. Whoever reads it back takes that as given (#1504), so nothing
// may be kept that does not meet it (#2262). The elements it was made from
// were checked when they were stored, so the goal may use what their types
// say.
bool Gen::keepsType(Location l, Value v, Type t, llvm::StringRef where,
                    Keep how, bool spec) {
  if (contract_ || ghost_)
    return true;
  {
    llvm::SaveAndRestore recs(recs_, Recs::none);
    if (!keepsFacts(l, v, t, where, how))
      return false;
  }
  // A spec array's elements were asked for one by one (genLocalArray).
  if (how == Keep::made && mlir::isa<ArrayType>(t))
    return true;
  return keepsRecs(l, v, t, where, how, spec);
}

// The same of what `v` holds of recursive types, asked apart: the verifier
// knows it of what code made, so it is a goal where spec state holds one that
// a contract made (#2221).
bool Gen::keepsRecs(Location l, Value v, Type t, llvm::StringRef where,
                    Keep how, bool spec) {
  llvm::SaveAndRestore recs(recs_, spec ? Recs::all : Recs::spec);
  llvm::SaveAndRestore only(onlyRecs_, true);
  return keepsFacts(l, v, t, where, how);
}

bool Gen::keepsFacts(Location l, Value v, Type t, llvm::StringRef where,
                     Keep how) {
  if (!holdsRefined(t))
    return true;
  // An element, or what a call gives back, as it is. A constructor is not a
  // slot: its payload is taken to meet the `where` even with empty slices,
  // which an element moved out of its slot left there.
  if (mlir::Operation *op = v.getDefiningOp();
      op && how == Keep::slot && !mlir::isa<ArrayType>(t) &&
      (mlir::isa<LoadOp>(op) ||
       (mlir::isa<mlir::func::CallOp>(op) && !onlyRecs_)))
    return true;
  llvm::SmallVector<Value> facts, given;
  if (!typeFacts(v, t, facts))
    return false;
  if (facts.empty())
    return true;
  llvm::SetVector<Value> loads;
  bool made = how != Keep::slot && how != Keep::payload;
  if (!made)
    loadsWithin(v, loads);
  for (Value x : loads) {
    llvm::SmallVector<Value> says;
    if (!typeFacts(x, x.getType(), says))
      return false;
    if (says.empty())
      continue;
    Value all = allOf(l, says);
    if (viewsStorage(x.getType())) {
      Value held = slotHeld(l, x);
      if (!held)
        continue;
      all = implies(l, held, all);
    }
    given.push_back(all);
  }
  Value holds = allOf(l, facts);
  // What starts with empty slices is as one moved out: not held yet.
  if (how == Keep::made && viewsStorage(t) && !mlir::isa<ArrayType>(t))
    if (Value held = slotHeld(l, v))
      holds = implies(l, held, holds);
  if (!given.empty())
    holds = implies(l, allOf(l, given), holds);
  auto a = create<contract::AssertOp>(l, holds);
  // At a type parameter there is no `where` to break, so an instance that
  // has one is not proved by its generic's proof (dischargedByGeneric).
  if (made)
    a->setAttr("pia.type_default", b_.getUnitAttr());
  if (onlyRecs_)
    a->setAttr("pia.of_rec", b_.getUnitAttr());
  a->setAttr("pia.claim",
             b_.getStringAttr(cat(where, " meets the 'where' of its type '",
                                  typeName(t), "'")));
  return true;
}

// Whether a zero `t` holds a function, which would be a null reference. A zero
// variant is its first constructor, so a function in another one is not there.
bool Gen::zeroCalls(Type t) {
  if (mlir::isa<mlir::FunctionType>(t))
    return true;
  if (auto arr = mlir::dyn_cast<ArrayType>(t))
    return arr.getLength() != 0 && zeroCalls(arr.getElementType());
  auto record = mlir::dyn_cast<RecordType>(t);
  if (mlir::isa<RecType>(t) || (record && types_.isVariant(record))) {
    const sema::Ctor *c = types_.ctorsOf(t).front();
    return c->payload && zeroCalls(c->payload);
  }
  return record && llvm::any_of(record.getFieldTypes(),
                                [&](Type ft) { return zeroCalls(ft); });
}

// A false goal where a zero `t` holds a function: a call through it is proved
// from its arrow's contract, which null does not meet (#2568).
void Gen::keepsZeroCalls(Location l, Type t) {
  if (contract_ || ghost_ || !zeroCalls(t))
    return;
  auto a = create<contract::AssertOp>(l, boolConst(l, false));
  a->setAttr("pia.type_default", b_.getUnitAttr());
  a->setAttr("pia.claim",
             b_.getStringAttr(cat("zero is a value of '", typeName(t),
                                  "', which holds a function")));
}

// The same for what a zero `t` holds, also when its slices are empty: an
// integer is in its type's range (#2316), and a recursive value, its type's
// first constructor with a zero payload, meets what the payload says (#2315).
bool Gen::keepsZeros(Location l, Type t) {
  if (auto arr = mlir::dyn_cast<ArrayType>(t))
    return arr.getLength() == 0 || keepsZeros(l, arr.getElementType());
  if (auto record = mlir::dyn_cast<RecordType>(t))
    return llvm::all_of(record.getFieldTypes(),
                        [&](Type ft) { return keepsZeros(l, ft); });
  if (auto it = mlir::dyn_cast<IntType>(t);
      it && !it.contains(llvm::APInt(kWidth, 0))) {
    auto a = create<contract::AssertOp>(l, boolConst(l, false));
    a->setAttr("pia.type_default", b_.getUnitAttr());
    a->setAttr("pia.claim", b_.getStringAttr(cat("zero is in the range of '",
                                                 typeName(t), "'")));
    return true;
  }
  auto rec = mlir::dyn_cast<RecType>(t);
  if (!rec)
    return true;
  const sema::Ctor *c = types_.ctorsOf(rec).front();
  if (!c->payload)
    return true;
  llvm::SaveAndRestore recs(recs_, Recs::none);
  if (holdsRefined(c->payload)) {
    // Only the goal reads it, so codegen erases it as it does spec state.
    auto zeros = create<RegionOp>(l, ArrayType::get(&ctx_, 1, c->payload));
    zeros->setAttr(PiaDialect::getSpecStateAttrName(), b_.getUnitAttr());
    Value payload = create<LoadOp>(l, c->payload, zeros,
                                   create<mlir::arith::ConstantIndexOp>(l, 0));
    if (!keepsFacts(l, payload, c->payload,
                    cat("the zero payload of '", c->name, "'"),
                    Keep::madePayload))
      return false;
  }
  return keepsZeros(l, c->payload);
}

// The same for the value that a `cast` fills its view with, `t` made of
// `leaves`: a record's, or those of a recursive value's first constructor.
bool Gen::keepsDefault(Location l, Type t, llvm::ArrayRef<int64_t> leaves) {
  Keep how = Keep::made;
  if (auto rec = mlir::dyn_cast<RecType>(t)) {
    t = types_.ctorsOf(rec).front()->payload;
    how = Keep::madePayload;
  }
  if (contract_ || ghost_ || !t || !holdsRefined(t))
    return true;
  Value v = fromLeaves(l, t, leaves);
  // What has no default has no layout that a cast can fill (elementBytes).
  return !v || keepsType(l, v, t, "the default a cast fills in", how);
}

// Has the verifier tell the values that a recursive type has from the other
// terms of its datatype, for a quantifier or an axiom over it (#2221). Ranges
// are the verifier's to state. What a payload's records say of it is a spec
// function here, `tree.Node.where`, which declareDatatypes names.
bool Gen::quantifyRecursive(Type t) {
  llvm::SaveAndRestore slices(sliceFacts_, true);
  llvm::SaveAndRestore recs(recs_, Recs::none);
  if (auto arr = mlir::dyn_cast<ArrayType>(t))
    return quantifyRecursive(arr.getElementType());
  if (auto slice = mlir::dyn_cast<SliceType>(t))
    return quantifyRecursive(slice.getElementType());
  if (auto record = mlir::dyn_cast<RecordType>(t))
    return llvm::all_of(record.getFieldTypes(),
                        [&](Type ft) { return quantifyRecursive(ft); });
  auto rec = mlir::dyn_cast<RecType>(t);
  if (!rec || !quantifiedRecs_.insert(rec.getName().str()).second)
    return true;
  for (const sema::Ctor *c : types_.ctorsOf(rec)) {
    if (!c->payload)
      continue;
    if (!quantifyRecursive(c->payload))
      return false;
    if (refinesElements(c->payload) &&
        !statesPayload(whereOf(rec, *c), c->payload))
      return false;
    llvm::SaveAndRestore own(sliceFacts_, false);
    if (!statesPayload(whereOf(rec, *c, /*own=*/true), c->payload))
      return false;
  }
  return true;
}

// Whether `t` says more of the elements of a slice in it than their ranges.
bool Gen::refinesElements(Type t) {
  if (auto slice = mlir::dyn_cast<SliceType>(t))
    return holdsRefined(slice.getElementType());
  if (auto arr = mlir::dyn_cast<ArrayType>(t))
    return refinesElements(arr.getElementType());
  auto rec = mlir::dyn_cast<RecordType>(t);
  return rec && llvm::any_of(rec.getFieldTypes(),
                             [&](Type ft) { return refinesElements(ft); });
}

// A spec function `name` for what `payload` says of its value, if anything.
bool Gen::statesPayload(const std::string &name, Type payload) {
  if (!holdsRefined(payload))
    return true;
  Location l = b_.getUnknownLoc();
  OpBuilder::InsertionGuard guard(b_);
  b_.setInsertionPointToEnd(module_.getBody());
  auto fn = create<mlir::func::FuncOp>(
      l, name, b_.getFunctionType({payload}, {b_.getI1Type()}));
  fn.setPrivate();
  fn->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
  Block *entry = fn.addEntryBlock();
  b_.setInsertionPointToStart(entry);
  llvm::SmallVector<Value> facts;
  ++quantifierDepth_;
  bool typed = typeFacts(entry->getArgument(0), payload, facts);
  --quantifierDepth_;
  if (!typed)
    return false;
  create<mlir::func::ReturnOp>(l, allOf(l, facts));
  return true;
}

// With `own`, the one that says nothing of its slices' elements.
std::string Gen::whereOf(RecType rec, const sema::Ctor &c, bool own) {
  return cat(rec.getName().str(), ".", c.name, own ? ".own" : ".where");
}

Value Gen::allOf(Location l, llvm::ArrayRef<Value> facts) {
  Value all = facts.front();
  for (Value f : facts.drop_front())
    all = create<mlir::arith::AndIOp>(l, all, f);
  return all;
}

// A loop keeps what the types of the values it carries say of them,
// where only another module's functions can change one (`@sealed`): each
// of those gives back a value of the type, so no iteration can break it.
// A record this function may write to field by field may be between two
// writes, so its loops say what they keep.
bool Gen::keepSealed(llvm::ArrayRef<BindingPtr> vars) {
  return llvm::all_of(
      vars, [&](const BindingPtr &b) { return keepSealed(b->value, b->type); });
}

bool Gen::keepSealed(Value v, Type t) {
  auto rec = mlir::dyn_cast<RecordType>(t);
  if (!rec || !refined(t) || types_.isVariant(rec))
    return true;
  if (sealedElsewhere(rec)) {
    // The verifier follows a recursive value through a loop.
    llvm::SaveAndRestore recs(recs_, Recs::none);
    return refine(v, t, false, {}, /*loop=*/true);
  }
  for (auto [name, ft] : llvm::zip(rec.getFieldNames(), rec.getFieldTypes()))
    if (refined(ft) &&
        !keepSealed(create<FieldOp>(b_.getUnknownLoc(), ft, v, name), ft))
      return false;
  return true;
}

// An axiom (ADR 0036): its preconditions and postconditions, and its
// triggers, with no body. The verifier quantifies them over the
// parameters; nothing proves them, since without a model they are
// trusted.
void Gen::genAxiom(const Node &item, const sema::FuncSig &sig) {
  const Node &contracts = *item.kids[2];
  bool ensures = false;
  for (const syntax::NodePtr &c : contracts.kids) {
    if (c->kind == NodeKind::Requires || c->kind == NodeKind::Ensures) {
      R p = genPredicate(*c->kids[0]);
      if (!p)
        return;
      if (c->kind == NodeKind::Requires)
        create<contract::RequiresOp>(loc(*c), p->value);
      else
        create<contract::EnsuresOp>(loc(*c), p->value);
      ensures |= c->kind == NodeKind::Ensures;
    } else {
      fail(*c, "an axiom has only 'requires' and 'ensures'");
      return;
    }
  }
  if (!ensures) {
    fail(item, cat("the axiom '", sig.name,
                   "' states nothing: give it an "
                   "'ensures'"));
    return;
  }
  if (sig.result && !isUnit(sig.result)) {
    fail(item, "an axiom has no result: what it states goes in 'ensures'");
    return;
  }
  for (const Node *t : triggers_) {
    llvm::SmallVector<Value> terms;
    for (const syntax::NodePtr &k : t->kids) {
      R v = genContractExpr(*k, Type());
      if (!v)
        return;
      terms.push_back(v->value);
    }
    create<contract::TriggerOp>(loc(*t), terms);
  }
  create<mlir::func::ReturnOp>(loc(item), mlir::ValueRange{});
}

// A lemma proved in Lean (ADR 0061): its preconditions and
// postconditions, with no body, like an axiom's. Its proof is the Lean
// theorem its receipt names, for the statement `piac --emit-lean` wrote.
void Gen::genLeanLemma(const Node &item, const sema::FuncSig &sig) {
  if (sig.result && !isUnit(sig.result)) {
    fail(item, "a lemma returns unit: what it proves goes in 'ensures'");
    return;
  }
  for (const syntax::NodePtr &c : item.kids[2]->kids) {
    if (c->kind != NodeKind::Requires && c->kind != NodeKind::Ensures) {
      fail(*c, "a lemma proved in Lean states only 'requires' and "
               "'ensures'");
      return;
    }
    R p = genPredicate(*c->kids[0]);
    if (!p)
      return;
    if (c->kind == NodeKind::Requires)
      create<contract::RequiresOp>(loc(*c), p->value);
    else
      create<contract::EnsuresOp>(loc(*c), p->value);
  }
  create<mlir::func::ReturnOp>(loc(item), mlir::ValueRange{});
}

bool Gen::hasFlag(const Node &item, llvm::StringRef flag) {
  llvm::SmallVector<llvm::StringRef> words;
  llvm::StringRef(item.flags).split(words, ' ', -1, false);
  return llvm::is_contained(words, flag);
}

syntax::SourceLoc Gen::sourceLoc(Location l) {
  syntax::SourceLoc at;
  if (auto f = mlir::dyn_cast<mlir::FileLineColLoc>(l)) {
    at.line = f.getLine();
    at.column = f.getColumn();
  } else if (auto n = mlir::dyn_cast<mlir::NameLoc>(l)) {
    return sourceLoc(n.getChildLoc());
  } else if (auto f = mlir::dyn_cast<mlir::FusedLoc>(l);
             f && !f.getLocations().empty()) {
    return sourceLoc(f.getLocations().front());
  }
  return at;
}

// A spec function is pure and total, so the verifier can give its
// definition to the solver: no loops, no writes, no `abort`, and calls
// only to other spec functions. A recursive one needs a `decreases`
// measure, and spec functions cannot be mutually recursive yet. Lemmas
// are erased from code, so code cannot use what they compute.
// An ordinary function whose body is a definition, as a spec function's
// is: scalar parameters and result, and no loop, call, buffer, write or
// `abort`, so it always returns exactly what its body computes. A spec
// function may call one, such as a concept's `less` for u8, and the
// verifier unfolds it there (docs/verifier.md).
// A record of scalars counts as scalars: the verifier splits it into
// its fields, as for a lambda's closure (ADR 0044). A call is allowed
// to a spec function or another such function, without recursion.
bool Gen::scalarish(mlir::Type t) {
  if (mlir::isa<IntType>(t) || t.isInteger(1))
    return true;
  if (auto r = mlir::dyn_cast<RecordType>(t)) {
    for (mlir::Type f : r.getFieldTypes())
      if (!scalarish(f))
        return false;
    return true;
  }
  return false;
}

bool Gen::definesValue(mlir::func::FuncOp f) {
  std::set<mlir::Operation *> visiting;
  return definesValue(f, visiting);
}

bool Gen::definesValue(mlir::func::FuncOp f,
                       std::set<mlir::Operation *> &visiting) {
  if (!f || f.isExternal() || f.getNumResults() != 1)
    return false;
  // An imported function means what its interface's contract says.
  if (f->hasAttr(PiaDialect::getImportAttrName()))
    return true;
  if (!scalarish(f.getFunctionType().getResult(0)))
    return false;
  for (mlir::Type t : f.getFunctionType().getInputs())
    if (!scalarish(t))
      return false;
  if (!visiting.insert(f.getOperation()).second)
    return false;
  auto module = f->getParentOfType<mlir::ModuleOp>();
  bool ok = true;
  f.walk([&](mlir::Operation *op) {
    if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      auto callee = module
                        ? module.lookupSymbol<mlir::func::FuncOp>(c.getCallee())
                        : mlir::func::FuncOp();
      if (!callee || !(callee->hasAttr(PiaDialect::getSpecAttrName()) ||
                       definesValue(callee, visiting)))
        ok = false;
    } else if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp, AbortOp, LoadOp,
                         StoreOp>(op)) {
      ok = false;
    }
  });
  visiting.erase(f.getOperation());
  return ok;
}

void Gen::checkGhosts() {
  auto isSpec = [](mlir::func::FuncOp f) {
    return f && f->hasAttr(PiaDialect::getSpecAttrName());
  };
  std::map<std::string, std::vector<std::string>> calls;
  // Nothing here changes the module's functions (#1803).
  mlir::SymbolTable symbols(module_);
  for (auto f : module_.getOps<mlir::func::FuncOp>()) {
    if (!isSpec(f) || f.isExternal())
      continue; // abstract: no body
    std::string name = f.getSymName().str();
    f.walk([&](mlir::Operation *op) {
      if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(op))
        diags_.error(sourceLoc(op->getLoc()),
                     "a spec function cannot contain a loop; write it "
                     "with recursion and 'decreases'");
      else if (mlir::isa<StoreOp>(op))
        diags_.error(sourceLoc(op->getLoc()),
                     "a spec function cannot write to a buffer");
      else if (mlir::isa<AddressOp>(op) && op->hasAttr("pia.bytes"))
        diags_.error(sourceLoc(op->getLoc()),
                     "a spec function is given what a buffer holds and not "
                     "where it is, so it cannot take an 'unsafe pointer'; "
                     "write it in the contract itself");
      else if (mlir::isa<AbortOp>(op))
        diags_.error(sourceLoc(op->getLoc()),
                     "a spec function cannot 'abort'; give it a "
                     "precondition instead");
      else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
        auto callee = symbols.lookup<mlir::func::FuncOp>(call.getCallee());
        if (isSpec(callee))
          calls[name].push_back(call.getCallee().str());
        else if (!definesValue(callee))
          diags_.error(sourceLoc(op->getLoc()),
                       cat("a spec function can call only spec functions and "
                           "pure functions of scalars (no loop, call, buffer "
                           "or 'abort'), and '",
                           call.getCallee().str(), "' is neither"));
      }
    });
    bool recursive = llvm::is_contained(calls[name], name);
    bool measured =
        !f.getBody().front().getOps<contract::DecreasesOp>().empty();
    if (recursive && !measured)
      diags_.error(sourceLoc(f.getLoc()),
                   cat("the recursive spec function '", name,
                       "' needs a 'decreases' measure"));
  }
  // A cycle through two or more spec functions.
  for (auto &[name, callees] : calls) {
    std::set<std::string> seen;
    std::vector<std::string> work;
    for (const std::string &c : callees)
      if (c != name)
        work.push_back(c);
    while (!work.empty()) {
      std::string c = work.back();
      work.pop_back();
      if (!seen.insert(c).second)
        continue;
      if (c == name) {
        auto f = module_.lookupSymbol<mlir::func::FuncOp>(name);
        diags_.error(sourceLoc(f.getLoc()),
                     cat("spec functions cannot be mutually recursive yet: '",
                         name, "' calls itself through other spec functions"));
        break;
      }
      for (const std::string &d : calls[c])
        work.push_back(d);
    }
  }
}

// A `@refutable` lemma's claim is false in some model of the axioms, so
// nothing may assume it (ADR 0102, section 3).
void Gen::checkRefutable() {
  std::set<std::string> refutable;
  for (auto f : module_.getOps<mlir::func::FuncOp>())
    if (f->hasAttr("pia.refutable"))
      refutable.insert(f.getSymName().str());
  if (refutable.empty())
    return;
  module_.walk([&](mlir::func::CallOp c) {
    if (refutable.count(c.getCallee().str()))
      diags_.error(sourceLoc(c.getLoc()),
                   cat("'", c.getCallee().str(),
                       "' is @refutable: its claim need not hold, so no "
                       "proof can call it (ADR 0102)"));
  });
}

// A model defines each abstract function with the theory's type, its
// sorts replaced by the model's (ADR 0036).
void Gen::checkModels() {
  for (const auto &entry : theoryInfo_.modelOf) {
    const std::string &item = entry.first;
    const std::string &model = entry.second;
    if (theoryInfo_.obligations.count(item) ||
        theoryInfo_.applies.count(item) || theoryInfo_.carriers.count(item) ||
        theoryInfo_.witnesses.count(item))
      continue;
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(item);
    if (!f)
      continue;
    std::string member = item.substr(model.size()); // ".x"
    mlir::func::FuncOp abstract;
    std::string theory;
    for (const auto &[t, m] : theoryInfo_.modelled)
      if (m == model)
        theory = t;
    for (const auto &[t, m] : theoryInfo_.foreignModelled)
      if (m == model)
        theory = t;
    abstract = module_.lookupSymbol<mlir::func::FuncOp>(theory + member);
    if (!abstract)
      continue;
    auto as = [&](Type t) -> Type {
      if (auto so = mlir::dyn_cast<SortType>(t)) {
        std::string name = so.getName().str();
        if (Type m = types_.named(model + name.substr(theory.size())))
          return m;
      }
      return t;
    };
    mlir::FunctionType want = abstract.getFunctionType();
    mlir::FunctionType have = f.getFunctionType();
    bool same = want.getNumInputs() == have.getNumInputs() &&
                want.getNumResults() == have.getNumResults();
    for (unsigned i = 0; same && i < want.getNumInputs(); ++i)
      same = as(want.getInput(i)) == have.getInput(i);
    for (unsigned i = 0; same && i < want.getNumResults(); ++i)
      same = as(want.getResult(i)) == have.getResult(i);
    if (!same) {
      std::string w;
      for (unsigned i = 0; i < want.getNumInputs(); ++i)
        w += cat(typeName(as(want.getInput(i))), " -> ");
      w += want.getNumResults() ? typeName(as(want.getResult(0))) : "unit";
      diags_.error(sourceLoc(f.getLoc()),
                   cat("the model '", model, "' defines '", theory, member,
                       "' with the wrong type: in this model it is ", w));
    }
  }
}

// Every axiom needs a trigger, or the solver would never use it, or use
// it without limit (ADR 0036).
void Gen::checkAxioms() {
  for (auto f : module_.getOps<mlir::func::FuncOp>()) {
    if (!f->hasAttr(PiaDialect::getAxiomAttrName()))
      continue;
    // A buffer parameter is quantified as its contents and its length;
    // a buffer of slices would need its elements' lengths too.
    for (mlir::Type t : f.getFunctionType().getInputs()) {
      mlir::Type e;
      if (auto a = mlir::dyn_cast<ArrayType>(t))
        e = a.getElementType();
      if (auto sl = mlir::dyn_cast<SliceType>(t))
        e = sl.getElementType();
      if (e && mlir::isa<ArrayType, SliceType>(e)) {
        diags_.error(sourceLoc(f.getLoc()),
                     "an axiom's buffer parameters hold values, not "
                     "buffers");
        return;
      }
    }
    verify::AxiomTriggers t = verify::axiomTriggers(module_, f);
    if (t.triggers.empty() && !t.error.empty())
      diags_.error(sourceLoc(f.getLoc()),
                   cat("the axiom '", f.getSymName().str(),
                       "' has no trigger: ", t.error));
  }
}

// `@overflow(wrap)` on the return annotation sets the function's mode.
// A generated case says what it checks, so that its goal reads as the
// case and not as a lemma's postcondition (ADR 0056). A specification
// check that fails means no result could meet the contract at the case's
// inputs: the contract is wrong, whatever the code does, and the hint
// says so rather than letting the case pass from a contradiction.
bool Gen::genCase(const Node &a, bool isLemma, mlir::func::FuncOp fn) {
  const char *usage = "@case takes spec, oracle or law, the function (or "
                      "the axiom), the case's number and, for a sampled "
                      "row, its seed, as in @case(spec, clamp, 3)";
  // The oracle of a function with `inout` parameters is a function too,
  // since a lemma takes none (#1711).
  if (!isLemma && (a.kids.empty() || a.kids[0]->text != "oracle")) {
    fail(a, "@case applies only to a lemma");
    return false;
  }
  // A sampled row's seed comes fourth (ADR 0093, section 4).
  if ((a.kids.size() != 3 && a.kids.size() != 4) ||
      a.kids[0]->kind != NodeKind::Name || a.kids[1]->kind != NodeKind::Name ||
      a.kids[2]->kind != NodeKind::IntLit ||
      (a.kids.size() == 4 && a.kids[3]->kind != NodeKind::IntLit)) {
    fail(a, usage);
    return false;
  }
  const std::string &what = a.kids[0]->text;
  std::string f = cat("'", a.kids[1]->text, "'");
  std::string k = cat("case ", a.kids[2]->text,
                      (a.kids.size() == 4 ? cat(" (seed ", a.kids[3]->text, ")")
                                          : std::string()),
                      ": ");
  std::string claim, hint;
  if (what == "spec") {
    claim = cat(k, "some result can meet the ensures of ", f);
    hint =
        cat("specification failure: no value of ", f,
            "'s result type satisfies its ensures at these inputs, so the "
            "contract is wrong, whatever the code does; correct the ensures, "
            "or add a requires that rules these inputs out");
  } else if (what == "oracle") {
    claim = cat(k, f, " meets its ensures");
    hint = cat(f, " breaks its contract at these inputs");
  } else if (what == "law") {
    // An instance of a theory's axiom over terms the theory builds, or
    // of a concept's law at a type (ADR 0093): `f` is the axiom or law.
    claim = cat(k, f, " holds of these values");
    hint = cat(f, " is false of these values, so the model or the "
                  "functions that meet it, or the axiom or law itself, is "
                  "wrong");
  } else {
    fail(a, usage);
    return false;
  }
  fn->setAttr("pia.obligation", b_.getStringAttr(claim));
  fn->setAttr("pia.case_failure", b_.getStringAttr(hint));
  return true;
}

// The level that `@acquires(2)`, or `@acquires(l)` for a type parameter `l`,
// names. No level while `l` stands for every type, since each instance is
// checked by itself. Null after an error.
std::optional<std::optional<unsigned>> Gen::acquiredLevel(const Node &a) {
  if (a.kids.size() == 1 && a.kids[0]->kind == NodeKind::IntLit) {
    if (auto level = sema::lockLevel(cat("@level(", a.kids[0]->text, ")")))
      return level;
  } else if (a.kids.size() == 1 && a.kids[0]->kind == NodeKind::Name) {
    Type t = types_.resolve(
        *syntax::makeNode(NodeKind::TypeName, a.kids[0]->loc, a.kids[0]->text));
    if (!t)
      return std::nullopt;
    if (standIns_.contains(t))
      return std::optional<unsigned>();
    if (auto level = sema::lockLevel(typeName(t)))
      return level;
    fail(a, cat("'", a.kids[0]->text, "' is ", typeName(t),
                ", and a lock's level is written '@level(2)'"));
    return std::nullopt;
  }
  fail(a, "@acquires takes the lowest level of the locks the function may "
          "take, from 0 to 65535, as in '@acquires(2)', or the type "
          "parameter that is one");
  return std::nullopt;
}

bool Gen::genAttributes(const Node &attrs) {
  for (const syntax::NodePtr &a : attrs.kids) {
    if (a->text == "overflow" && a->kids.size() == 1 &&
        a->kids[0]->kind == NodeKind::Name) {
      const std::string &m = a->kids[0]->text;
      if (m == "proof")
        overflow_ = OverflowMode::proof;
      else if (m == "wrap")
        overflow_ = OverflowMode::wrap;
      else if (m == "saturate")
        overflow_ = OverflowMode::saturate;
      else if (m == "trap")
        overflow_ = OverflowMode::trap;
      else {
        fail(*a, "@overflow takes proof, wrap, saturate or trap");
        return false;
      }
      continue;
    }
    // A string, or the name a metaprogram splices from one.
    if (a->text == "claim" && a->kids.size() == 1 &&
        (a->kids[0]->kind == NodeKind::StringLit ||
         a->kids[0]->kind == NodeKind::Name)) {
      const std::string &t = a->kids[0]->text;
      claim_ = a->kids[0]->kind == NodeKind::StringLit && t.size() >= 2
                   ? t.substr(1, t.size() - 2)
                   : t;
      continue;
    }
    // `@fp(reassoc)`, `@fp(contract)` or both (ADR 0012): the licence
    // to reorder the function's float sums and products and to fuse a
    // multiply and an add into one FMA. It rides on each float op as
    // its fast-math flags, which LLVM's vectoriser and instruction
    // selection read, so it reaches no other function, not even one
    // this one calls.
    if (a->text == "fp") {
      auto flags = mlir::arith::FastMathFlags::none;
      bool names = !a->kids.empty();
      for (const syntax::NodePtr &k : a->kids) {
        if (k->kind == NodeKind::Name && k->text == "reassoc")
          flags = flags | mlir::arith::FastMathFlags::reassoc;
        else if (k->kind == NodeKind::Name && k->text == "contract")
          flags = flags | mlir::arith::FastMathFlags::contract;
        else
          names = false;
      }
      if (!names) {
        fail(*a, "@fp takes reassoc, contract or both, as in "
                 "@fp(reassoc, contract)");
        return false;
      }
      fpFlags_ = fpFlags_ | flags;
      continue;
    }
    // `@opaque` (ADR 0063): the definition is a fact only where a proof
    // reveals it.
    if (a->text == "opaque" && a->kids.empty()) {
      opaque_ = true;
      continue;
    }
    if (a->text == "fuel" && a->kids.size() == 1 &&
        a->kids[0]->kind == NodeKind::IntLit) {
      auto lit = sema::parseIntLiteral(a->kids[0]->text);
      if (!lit || !lit->suffix.empty() || lit->value.isZero() ||
          lit->value.ugt(16)) {
        fail(*a, "@fuel takes a number from 1 to 16");
        return false;
      }
      fuel_ = static_cast<unsigned>(lit->value.getZExtValue());
      continue;
    }
    // `@solver(nlsat)` or `@solver(tactic = "(then simplify smt)")`
    // chooses the Z3 strategy for the function's goals (ADR 0036).
    if (a->text == "solver") {
      std::string strategy;
      // `nlsat` names Z3's nonlinear real arithmetic strategy,
      // `qfnra-nlsat`, which prepares the goal for the nlsat tactic.
      if (a->kids.size() == 1 && a->kids[0]->kind == NodeKind::Name)
        strategy =
            a->kids[0]->text == "nlsat" ? "qfnra-nlsat" : a->kids[0]->text;
      else if (a->kids.size() == 1 && a->kids[0]->kind == NodeKind::NamedArg &&
               a->kids[0]->text == "tactic" &&
               a->kids[0]->kids[0]->kind == NodeKind::StringLit) {
        strategy = a->kids[0]->kids[0]->text;
        if (strategy.size() >= 2 && strategy.front() == '"' &&
            strategy.back() == '"')
          strategy = strategy.substr(1, strategy.size() - 2);
      }
      if (strategy.empty()) {
        fail(*a, "@solver takes a Z3 tactic's name, as in @solver(nlsat), "
                 "or a strategy, as in @solver(tactic = \"(then simplify "
                 "smt)\")");
        return false;
      }
      if (std::optional<std::string> why = verify::checkStrategy(strategy)) {
        fail(*a, cat("@solver: ", *why));
        return false;
      }
      solver_ = strategy;
      continue;
    }
    // `@variadic(n)` on a foreign declaration: the C function has n
    // named parameters, and the rest are its variadic ones (ADR 0051).
    if (a->text == "variadic" && a->kids.size() == 1 &&
        a->kids[0]->kind == NodeKind::IntLit) {
      auto lit = sema::parseIntLiteral(a->kids[0]->text);
      if (!lit || !lit->suffix.empty() || lit->value.ugt(64)) {
        fail(*a, "@variadic takes the number of the C function's named "
                 "parameters");
        return false;
      }
      variadic_ = static_cast<unsigned>(lit->value.getZExtValue());
      variadicNode_ = a.get();
      continue;
    }
    // `@stack(n)` on a foreign declaration: the C function uses at most n
    // bytes of stack, which nothing checks (ADR 0119, section 6).
    if (a->text == "stack") {
      auto lit = a->kids.size() == 1 && a->kids[0]->kind == NodeKind::IntLit
                     ? sema::parseIntLiteral(a->kids[0]->text)
                     : std::nullopt;
      if (!lit || !lit->suffix.empty() || lit->value.getActiveBits() > 31) {
        fail(*a, "@stack takes the most bytes of stack the C function uses, "
                 "as in @stack(512)");
        return false;
      }
      stack_ = int64_t(lit->value.getZExtValue());
      stackNode_ = a.get();
      continue;
    }
    // `@frame(n)`: the function's own frame is at most n bytes, which the
    // proof reads (framePromise) and the object check holds it to.
    if (a->text == "frame") {
      if (!frameBytes(*a)) {
        fail(*a, "@frame takes the most bytes the function's own frame may "
                 "have, 16 or more, as in @frame(512)");
        return false;
      }
      frameNode_ = a.get();
      continue;
    }
    // `@lower("mlir")` gives the function an MLIR form, which codegen
    // puts in place of the body (ADR 0065). A metaprogram's call,
    // `@lower(gen args)`, has become the string it computed by now.
    if (a->text == "lower") {
      if (a->kids.size() != 1 || a->kids[0]->kind != NodeKind::StringLit) {
        fail(*a, "@lower takes one string of MLIR, or a call of a 'let "
                 "meta' that computes one, as in "
                 "@lower(\"linalg.matmul ins($a, $b : $a.type, $b.type) "
                 "outs($c : $c.type)\")");
        return false;
      }
      lower_ = a.get();
      continue;
    }
    // `@reenters`: a call may run code its caller cannot name, on another
    // stack or called back by C, which may come back to this module and
    // change its statics (ADR 0120). Read by saysReenters.
    if (a->text == "reenters" && a->kids.empty())
      continue;
    // `@spreads`: a call runs a `spread` on this machine's threads. Written
    // by piac into interfaces (staticEffects).
    if (a->text == "spreads" && a->kids.empty())
      continue;
    // `@changes("M.t.s")`: the statics of generic types an imported
    // function may change (#1840), as its interface says; `@reads(...)`,
    // those it only reads. `@changes(s)` names a state, and is a promise that
    // no other that an interface lists changes (ADR 0144, section 2).
    if ((a->text == "changes" || a->text == "reads") &&
        llvm::all_of(a->kids, [](const syntax::NodePtr &k) {
          return k->kind == NodeKind::StringLit;
        }))
      continue;
    if (a->text == "changes") {
      if (!checkChanges(*a, /*entry=*/false))
        return false;
      continue;
    }
    // `@stores("x")`: the arguments that a call may keep in a module state,
    // and none that it leaves out (checkStores); `@derived(...)`, the same as
    // piac wrote it in an interface (ADR 0141).
    if (a->text == "stores" &&
        llvm::all_of(a->kids, [](const syntax::NodePtr &k) {
          return k->kind == NodeKind::StringLit;
        }))
      continue;
    if (a->text == "derived")
      continue;
    // `@collective(xs)`: every iteration of a spread calls the function
    // once, together, over the slice of their arguments for `xs` (ADR
    // 0086); checked with the signature.
    if (a->text == "collective" &&
        llvm::all_of(a->kids, [](const syntax::NodePtr &k) {
          return k->kind == NodeKind::Name;
        })) {
      collective_ = a.get();
      continue;
    }
    // `@deref` on a foreign declaration: the C function returns a
    // pointer to the result, and the call reads through it, so the
    // pointer never reaches Pia. errno is the case (ADR 0057, section 5).
    if (a->text == "deref" && a->kids.empty()) {
      deref_ = a.get();
      continue;
    }
    // `@threadsafe` on a foreign declaration: calls of it from several
    // tasks may overlap (docs/concurrency.md, section 3).
    if (a->text == "threadsafe" && a->kids.empty()) {
      threadsafe_ = a.get();
      continue;
    }
    // `@anyorder`: `piac --test` runs the function in every order its
    // threads could take (#81), so it is given nothing and says whether all
    // went well.
    if (a->text == "anyorder" && a->kids.empty()) {
      anyOrder_ = a.get();
      continue;
    }
    // `@blocking` on a foreign declaration: a call may keep its thread, and
    // every task on it, until something outside the program happens
    // (docs/concurrency.md, "Blocking calls").
    if (a->text == "blocking" && a->kids.empty()) {
      blocking_ = a.get();
      continue;
    }
    // `@acquires(n)` on a function: it may take locks of level n and up,
    // and the functions it is given run under one of level n, so they may
    // only take higher ones (docs/concurrency.md, "Locks").
    if (a->text == "acquires") {
      acquires_ = a.get();
      continue;
    }
    // `@serial` on a foreign declaration: any task may call it, and each
    // call holds a lock that every such function of the program shares
    // (docs/concurrency.md, "Foreign code").
    if (a->text == "serial" && a->kids.empty()) {
      serial_ = a.get();
      continue;
    }
    // `@length(n)` on a foreign declaration: the C function returns a
    // pointer to `n` elements, such as the pages `mmap` maps, and the
    // call gives a slice of them; checked with the signature.
    if (a->text == "length" && a->kids.size() == 1 &&
        a->kids[0]->kind == NodeKind::Name) {
      length_ = a.get();
      continue;
    }
    // `@allow(range_requires)` silences a lint (ADR 0037); lints run on
    // the syntax tree, so there is nothing to generate.
    // `@trigger(t1, t2)` on an axiom: one pattern (ADR 0036).
    if (a->text == "trigger" && !a->kids.empty()) {
      triggers_.push_back(a.get());
      continue;
    }
    // `@owns(buf, owner, b)`: the function touches only the cells c of
    // `buf` with `owner.[c] = b` (ADR 0060); checked with the body.
    if (a->text == "owns" && a->kids.size() == 3 &&
        llvm::all_of(a->kids, [](const syntax::NodePtr &k) {
          return k->kind == NodeKind::Name;
        })) {
      owns_.push_back(a.get());
      continue;
    }
    // `@case(spec, f, k)` or `@case(oracle, f, k)` on a lemma that a
    // test generator wrote (ADR 0056); checked once the lemma is known.
    if (a->text == "case") {
      case_ = a.get();
      continue;
    }
    // `@init`: the module's init, which the launch runs before `main`
    // (ADR 0033); syntax::moduleInit checks its shape, and sema's
    // moduleState generates the call.
    if (a->text == "init" && a->kids.empty())
      continue;
    if (a->text == "allow" && !a->kids.empty()) {
      bool names = true;
      for (const syntax::NodePtr &k : a->kids)
        names &= k->kind == NodeKind::Name;
      if (names)
        continue;
      fail(*a, "@allow takes lint names, such as @allow(range_requires)");
      return false;
    }
    fail(*a, cat("the attribute @", a->text, " is not supported yet"));
    return false;
  }
  return true;
}

// The one counter a predicate reads `spent` of, or empty: a lambda in
// it that names `cost of g` names g's bound on that counter, as in
// `invariant spent calls <= total i (let ... => cost of same ...)`.
void Gen::spentCounters(const Node &n, std::set<std::string> &out) {
  if (n.kind == NodeKind::Apply && n.kids.size() == 2 &&
      n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "spent" &&
      n.kids[1]->kind == NodeKind::Name)
    out.insert(n.kids[1]->text);
  for (const NodePtr &k : n.kids)
    if (k)
      spentCounters(*k, out);
}

// Whether n has a lambda whose body reads `cost of`.
bool Gen::lambdaReadsCost(const Node &n, bool inLambda) {
  if (inLambda && n.kind == NodeKind::Name && n.text == "cost of")
    return true;
  bool in = inLambda || n.kind == NodeKind::Lambda;
  for (const NodePtr &k : n.kids)
    if (k && lambdaReadsCost(*k, in))
      return true;
  return false;
}

R Gen::genPredicate(const Node &n) {
  std::string savedCounter = costCounter_;
  if (costCounter_.empty()) {
    std::set<std::string> counters;
    spentCounters(n, counters);
    if (counters.size() == 1)
      costCounter_ = *counters.begin();
  }
  // A lambda that reads `cost of` outside a cost clause, as in `requires
  // capr xs a m (let [x] (e : k) : usize => cost of less x e) w`, is
  // about no one counter, so the predicate holds on each: it is made
  // once for calls and once for iterations, the same two at a caller
  // and in the callee, and the copies are and-ed (ADR 0128, rung A).
  if (costCounter_.empty() && lambdaReadsCost(n)) {
    Value all;
    R last = std::nullopt;
    for (const char *c : {"calls", "iterations"}) {
      costCounter_ = c;
      last = genContractExpr(n, boolType());
      costCounter_ = savedCounter;
      if (!last)
        return last;
      if (!isBool(last->type))
        return fail(
            n, cat("a contract must be a bool, found ", typeName(last->type)));
      all = all ? create<mlir::arith::AndIOp>(loc(n), all, last->value)
                : last->value;
    }
    return TV{all, last->type};
  }
  R p = genContractExpr(n, boolType());
  costCounter_ = savedCounter;
  if (!p)
    return p;
  if (!isBool(p->type))
    return fail(n, cat("a contract must be a bool, found ", typeName(p->type)));
  return p;
}

// `ownMode` for a spec function's body, which computes in the mode its
// @overflow states, as code does: `mulw a b = a * b` with
// @overflow(wrap) is the wrapped product.
// A spec function's body. One that reads `cost of` outside any cost
// clause, itself, as `let spec same_cost a b = ... cost of same x y`, or
// through its lambdas, as `let spec ceil m x = top xs n (let [x] (e : k)
// : usize => cost of less x e)`, is about no one counter, so it is made once
// for calls and once for iterations and means the larger of the two (both,
// for a bool), which bounds the read on either counter: a caller passes
// it where a callee's `requires` caps both (ADR 0128, rung A). The
// verifier knows the larger only as at least each (pia.cost_max).
R Gen::genSpecBody(const Node &body, Type result) {
  if (!costCounter_.empty() || !lambdaReadsCost(body, true))
    return genContractExpr(body, result, true);
  Location l = loc(body);
  std::optional<TV> all;
  for (const char *c : {"calls", "iterations"}) {
    std::string saved = std::exchange(costCounter_, c);
    R v = genContractExpr(body, result, true);
    costCounter_ = saved;
    if (!v)
      return v;
    if (!all) {
      all = v;
      continue;
    }
    if (isBool(v->type)) {
      all->value = create<mlir::arith::AndIOp>(l, all->value, v->value);
      continue;
    }
    if (!mlir::isa<IntType, UnboundedIntType>(v->type) || v->type != all->type)
      return fail(body, cat("a spec function that reads 'cost of' "
                            "outside a cost clause returns a bool or an "
                            "integer, found ",
                            typeName(v->type)));
    Value below =
        mlir::isa<UnboundedIntType>(v->type)
            ? create<ExactCmpOp>(l, b_.getI1Type(),
                                 CmpPredicateAttr::get(&ctx_, CmpPredicate::le),
                                 all->value, v->value)
            : cmp(l, CmpPredicate::le, all->value, v->value);
    auto thenBlock = std::make_unique<Block>();
    auto elseBlock = std::make_unique<Block>();
    {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToEnd(thenBlock.get());
      create<mlir::scf::YieldOp>(l, mlir::ValueRange{v->value});
      b_.setInsertionPointToEnd(elseBlock.get());
      create<mlir::scf::YieldOp>(l, mlir::ValueRange{all->value});
    }
    mlir::scf::IfOp larger = makeIf(l, mlir::TypeRange{v->type}, below,
                                    std::move(thenBlock), std::move(elseBlock));
    // The verifier reads it as a bound on both, not their maximum: no
    // case split, and any proof over a bound holds for the maximum.
    larger->setAttr("pia.cost_max", b_.getUnitAttr());
    all->value = larger.getResult(0);
  }
  return all;
}

R Gen::genLetIn(const Node &n, Type expected) {
  // `_` names nothing, so any number of them nest (#1994). Each has a name
  // of its own inside, which the end of its scope drops its value by.
  if (n.text == "_" && lookup("_")) {
    NodePtr named = syntax::clone(n);
    named->text = primed("_");
    return genLetIn(*keep(std::move(named)), expected);
  }
  if (n.flags == sema::kStateBefore) {
    R was = genContractExpr(*n.kids[3], Type());
    if (!was)
      return was;
    // The call would write through what these hold.
    if (holdsBuffer(was->type) || holdsArray(was->type))
      return fail(n, cat("'", typeName(was->type), "' holds memory"));
    pushScope();
    bind(n.text, was->value, was->type, false)->spec = true;
    R r = genExpr(*n.kids[4], expected);
    popScope();
    return r;
  }
  const Node &params = *n.kids[0];
  const Node &ret = *n.kids[1];
  const Node &contracts = *n.kids[2];
  if (!params.kids.empty())
    return fail(n, cat("local functions are not supported yet; define '",
                       n.text, "' at the top level"));
  if (!contracts.kids.empty())
    return fail(*contracts.kids[0],
                "contracts on a local 'let' are not supported yet");
  // `let sq = let (x : i32) : i32 => x * x in sq 3` (ADR 0044): the
  // lambda is a function, and `sq` its name in the body.
  std::optional<Captures> letCaps;
  if (n.kids[3]->kind == NodeKind::Lambda && ret.kind == NodeKind::None &&
      !contract_ && !ghost_) {
    letCaps = capturesOf(*n.kids[3]);
    if (!letCaps)
      return std::nullopt;
  }
  if (letCaps && letCaps->empty()) {
    if (!checkFresh(n.text, n.loc))
      return std::nullopt;
    std::optional<std::string> symbol = liftLambda(*n.kids[3], nullptr, {}, "");
    if (!symbol)
      return std::nullopt;
    NodePtr body = syntax::clone(*n.kids[4]);
    std::map<std::string, std::string> rename{{n.text, *symbol}};
    if (body->kind == NodeKind::Name && body->text == n.text)
      body->text = *symbol;
    renameNames(*body, rename, nullptr);
    return genInstead(n, std::move(body), expected);
  }
  // `let h : (x : u8) -> u8 requires x < 100 = succ in h y`: a local
  // reference to a function (ADR 0071). It is fixed, so every call
  // through it reaches the function it was bound to, and is a direct
  // call of that function, or of a wrapper with the arrow's contract,
  // which checks the function against the arrow once, here.
  if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
      ret.kids[0]->kind == NodeKind::Annot &&
      ret.kids[0]->kids[1]->kind == NodeKind::ArrowType)
    return genReferenceLet(n, expected);
  // `let spec ref : mutable [u8; 4096] = zeros`: spec state (ADR 0058).
  bool isSpecLet = hasFlag(n, "spec");
  Type declared;
  std::string modifiers;
  if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
      ret.kids[0]->kind == NodeKind::Annot) {
    modifiers = ret.kids[0]->kids[0]->text;
  }
  // `let x : mutable = e` deduces its type from `e`, as a plain `let`
  // does (#453).
  bool deduced = ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
                 ret.kids[0]->kind == NodeKind::Annot &&
                 ret.kids[0]->kids[1]->kind == NodeKind::None;
  // `let t : literal = e`.
  bool isLiteral = ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
                   ret.kids[0]->kind == NodeKind::Annot &&
                   sema::isLiteral(*ret.kids[0], types_);
  if (isLiteral && !modifiers.empty())
    return fail(*ret.kids[0], cat("a literal is never written, so '", n.text,
                                  "' cannot be '", modifiers, "'"));
  if (deduced && ret.kids.size() > 1 && !ret.kids[1]->kids.empty())
    return fail(*ret.kids[1]->kids[0],
                "attributes on a local 'let' are not supported yet");
  if (!deduced && !isLiteral && ret.kind == NodeKind::RetAnnot &&
      !ret.kids.empty() && ret.kids[0]->kind == NodeKind::Annot) {
    declared = types_.resolveAnnot(*ret.kids[0]);
    if (!declared)
      return std::nullopt;
    if (!contract_ && !ghost_ && !isSpecLet)
      if (specInBuffer(declared))
        return fail(*ret.kids[0],
                    cat("'", n.text, "' has ", specInBufferMessage(declared)));
    if (ret.kids.size() > 1 && !ret.kids[1]->kids.empty())
      return fail(*ret.kids[1]->kids[0],
                  "attributes on a local 'let' are not supported yet");
  }
  const Node &valueNode = *n.kids[3];
  if (isSpecLet) {
    if (contract_ || ghost_)
      return fail(n, "'let spec' makes spec state in code; in a contract, "
                     "spec function or lemma everything is already spec, "
                     "so drop 'spec'");
    if (!declared)
      return fail(n, cat("a spec local needs its type, as in 'let spec ",
                         n.text, " : mutable [u8; 4096] = zeros'"));
    if (!mlir::isa<ArrayType>(declared) && !isSpecScalar(declared) &&
        !mlir::isa<IntType>(declared))
      return fail(*ret.kids[0],
                  cat("a spec local is a number or a fixed array, as in "
                      "'let spec ",
                      n.text,
                      " : mutable [u8; 4096] = zeros', for now (ADR 0058)"));
  }
  // A local array that is `mutable`, or whose literal computes its
  // elements, has storage of its own: a fresh array, filled from the
  // literal's elements or copied from the value. Arrays are values, so
  // a write through it reaches nothing else. So does a spec array, and
  // one made with `zeros`.
  auto localArray = mlir::dyn_cast_or_null<ArrayType>(declared);
  bool ownStorage = false;
  if (localArray && !contract_ && !ghost_) {
    bool isMut = sema::hasModifier(modifiers, "mutable");
    bool computed =
        valueNode.kind == NodeKind::ListLit && !constantElements(valueNode);
    ownStorage = isMut || computed || isSpecLet || isZeros(valueNode);
  }
  // A pattern's `inout` binder is a loan of its source, not a copy.
  bool ownsRecord = sema::hasModifier(modifiers, "mutable") && !contract_ &&
                    !ghost_ && !isSpecLet && !refLets_.count(&n);
  R v;
  std::optional<std::string> text;
  if (isLiteral) {
    text = needLiteral(valueNode, cat("'", n.text, "' is a string literal"));
    if (!text)
      return std::nullopt;
  } else if (mlir::isa_and_nonnull<SliceType>(declared) && !isSpecLet) {
    // A `let` that says `[u8]` holds bytes, and no longer a literal.
    text = literalText(valueNode);
  }
  if (text) {
    v = textValue(valueNode, *text, !isLiteral);
  } else if (ownStorage && isSpecLet) {
    // Its value is specification, which may read other spec state, and
    // its storage is marked for codegen to erase.
    contract_ = specArray_ = true;
    v = genLocalArray(valueNode, localArray);
    contract_ = specArray_ = false;
    // Its elements are values of their type as any others are.
    if (v && !keepsType(loc(valueNode), v->value, localArray, "the spec array",
                        Keep::made))
      return std::nullopt;
    if (v)
      v->value.getDefiningOp()->setAttr(PiaDialect::getSpecStateAttrName(),
                                        b_.getUnitAttr());
  } else if (ownStorage) {
    letStorage_ = true;
    v = genLocalArray(valueNode, localArray);
    letStorage_ = false;
  } else if (isSpecLet) {
    // A spec local may hold what a counter has spent so far, so that a
    // later assert or lemma call can state a step's charge from where the
    // step started (#1981).
    bool savedOk = spentOk_;
    contract_ = true;
    spentOk_ = true;
    freshOk_ = valueNode.kind == NodeKind::Apply &&
               valueNode.kids[0]->text == syntax::kNamesFresh;
    v = genExpr(valueNode, declared);
    freshOk_ = false;
    spentOk_ = savedOk;
    contract_ = false;
  } else {
    // `let r = m.[k]` binds the ref itself (ADR 0103).
    const Node *savedRefLet = refLet_;
    if (valueNode.kind == NodeKind::Index)
      refLet_ = &valueNode;
    ownsArrays_ = ownsRecord && valueNode.kind == NodeKind::RecordLit;
    v = genExpr(valueNode, declared);
    ownsArrays_ = false;
    refLet_ = savedRefLet;
    // Arrays are values: a local bound to another array's storage, a
    // name or a field of one, gets a copy, so a later write to the
    // other does not reach it.
    if (v && !contract_ && !ghost_ && mlir::isa<ArrayType>(v->type) &&
        (valueNode.kind == NodeKind::Name ||
         valueNode.kind == NodeKind::Field)) {
      auto at = mlir::cast<ArrayType>(v->type);
      Value storage = create<RegionOp>(loc(valueNode), at);
      create<CopyOp>(loc(valueNode), v->value, storage);
      v = TV{storage, at};
      ownStorage = true;
    }
    // So is a record's array: a write to one of a `mutable` record
    // reaches nothing the record was built from (#1770).
    if (v && ownsRecord && valueNode.kind != NodeKind::RecordLit &&
        !makesArrays(valueNode))
      v->value = ownArrays(loc(valueNode), v->value);
  }
  if (!v)
    return v;
  if (declared) {
    v = coerce(*v, declared, valueNode);
    if (!v)
      return v;
  }
  if (isUnit(v->type)) {
    // In a generic's instance at unit, `let r = f x in e` runs `f x`, and
    // each `r` in `e` is `()`.
    if (types_.standsForUnit())
      return genInstead(n, withUnit(*n.kids[4], n.text), expected);
    // In an instance the type may be a parameter's, which the generic cannot
    // tell from any other (#1958).
    if (!inInstance_)
      return fail(valueNode, cat("'", n.text, "' would have type unit"));
  }
  bool ownsSlots = !contract_ && !ghost_ && !isSpecLet && ownerArray(v->type);
  if (ownsSlots && valueNode.kind != NodeKind::ListLit && !isZeros(valueNode))
    return fail(valueNode, ownerArrayMessage(v->type));
  if (mlir::isa<AtomicType>(v->type) && sema::hasModifier(modifiers, "mutable"))
    return fail(n, cat("'", n.text,
                       "' is an atomic cell, which its "
                       "operations change in place; it is never reassigned, "
                       "so drop 'mutable'"));
  if (!checkFresh(n.text, n.loc))
    return std::nullopt;
  if (n.flags == "arena" && !mayBorrow(v->type))
    return fail(n, "'arena' must be a record holding the region, as in "
                   "'type { mem : [u8]; used : usize }'");
  if (const Node *l = sema::findLender(ret))
    return fail(*l, cat("'borrowed(", l->text,
                        ")' names the lender of a "
                        "function's result; a local's lenders come from its "
                        "value"));
  pushScope();
  BindingPtr b =
      bind(n.text, v->value, v->type, sema::hasModifier(modifiers, "mutable"));
  debugName(v->value, n.text, v->type, &n, &valueNode);
  // `| Some f -> f y` on an `option (u8 -> u8)`: the payload is a
  // reference of no contract, called through the bare arrow.
  if (auto ft = mlir::dyn_cast<mlir::FunctionType>(v->type);
      ft && bareReference(valueNode) && !b->arrowType)
    if (valueNode.kind != NodeKind::Name)
      b->arrowType = types_.bareArrow(ft);
  // A copied number or bool borrows nothing, whatever it was read from
  // (#1812).
  if (!copied(v->type))
    b->lenders = lendersOf(valueNode);
  // A value moved out of a static is lent from `program` (ADR 0120,
  // section 3), however its read was generated.
  if (valueNode.kind == NodeKind::Index && !valueNode.kids.empty() &&
      valueNode.kids[0]->kind == NodeKind::Name &&
      valueNode.kids[0]->flags.empty())
    if (BindingPtr s = lookup(valueNode.kids[0]->text); s && s->state)
      addLenders(b->lenders, s->lenders);
  if (isRefType(v->type) && valueNode.kind == NodeKind::Index) {
    if (!stableKey(*valueNode.kids[1]))
      return fail(*valueNode.kids[1], cat("the key of 'let ", n.text,
                                          " = m.[k]' is passed to "
                                          "'set' again when '",
                                          n.text,
                                          "' is written; bind it "
                                          "first, as in 'let k = ... in'"));
    b->refMap = valueNode.kids[0].get();
    b->refKey = valueNode.kids[1].get();
  }
  std::optional<std::pair<const Node *, const Node *>> mk =
      entryCall(valueNode);
  // Element 0 of `let e, inserted = insert m k v ? in`, as genRecordMatch
  // binds it.
  if (!mk && valueNode.kind == NodeKind::Field && valueNode.text == "_0" &&
      valueNode.kids.size() == 1 && valueNode.kids[0]->kind == NodeKind::Name)
    if (auto it = tupleSpots_.find(valueNode.kids[0]->text);
        it != tupleSpots_.end())
      mk = it->second;
  if (mk && isSpotType(v->type)) {
    auto [mapNode, keyNode] = *mk;
    if (mapNode->kind != NodeKind::Name || !mapNode->flags.empty())
      return fail(*mapNode, cat("'", spotMaker(valueNode, false),
                                "' takes the container by name, so "
                                "that '",
                                n.text, "' can write through it later"));
    if (!stableKey(*keyNode))
      return fail(*keyNode,
                  cat("the key of 'let ", n.text,
                      (valueNode.kind == NodeKind::Field ? ", inserted" : ""),
                      " = ", spotMaker(valueNode, true),
                      " ?' is passed to 'put_at' "
                      "again when '",
                      n.text,
                      "' is written; bind it first, as in "
                      "'let k = ... in'"));
    b->refMap = mapNode;
    b->refKey = keyNode;
  }
  // A record of fixed arrays reads its value's too, unless it is
  // `mutable`, whose arrays are its own.
  if (holdsBuffer(v->type) || (holdsArray(v->type) && !ownsRecord))
    b->holds = heldBy(valueNode);
  rebound(b, valueNode);
  b->writable = writable(valueNode);
  // A slice bound to a buffer a call may write, such as a range of a
  // writable buffer, `let o = xs.[1 .. 4]`, or a field of a `mutable`
  // record, `let ks = s.keys.slot`, may be written too, directly or by a
  // call (#1166).
  if (!contract_ && !ghost_ && mlir::isa<SliceType>(v->type) &&
      (valueNode.kind == NodeKind::Index ||
       valueNode.kind == NodeKind::Field) &&
      loanIn(valueNode).empty() && writableArgument(valueNode))
    b->writable = true;
  // A slice local is written, directly or through a call, only when it
  // is declared `mutable`: `let a : mutable = m` (Dean, #1166). A
  // pattern's binder, which no `let` declares, and a `let` irgen makes
  // keep the writability of what they bind.
  if (mlir::isa<SliceType>(v->type) && !madeLets_.count(&n) &&
      !sema::hasModifier(modifiers, "mutable"))
    b->writable = false;
  if (!b->isMutable && !b->spec && !mlir::isa<ArrayType>(v->type) &&
      wholeOf(&valueNode)->kind == NodeKind::Name)
    nameArrays(b, valueNode);
  b->closure = valueNode.kind == NodeKind::Lambda;
  b->borrowedPart = borrowedLets_.count(&n) > 0;
  // `let s = v.src`: a name for what a loan a record field holds reads
  // is a loan too, read-only, and its lender's to consume (ADR 0105).
  if (!contract_ && !ghost_ && lentReads_.count(&valueNode) &&
      owning(v->type)) {
    if (sema::hasModifier(modifiers, "mutable"))
      return fail(n, cat("'", spelled(valueNode),
                         "' holds a read-only loan of a value its record "
                         "does not own, so '",
                         n.text, "' cannot be 'mutable' (ADR 0105)"));
    lentMoves_.erase(&valueNode);
    b->borrowedPart = true;
  }
  // A pattern's `borrowed` or `inout` binder (ADR 0112, section 2) is a
  // loan of its source and of each part on the way to its element, and
  // of whatever the source borrows; an `inout` one writes back into its
  // source at every exit from its scope.
  const Node *writeBack = nullptr;
  if (auto r = refLets_.find(&n); r != refLets_.end()) {
    const RefLet &ref = r->second;
    b->refMode = ref.mode;
    b->writable = false;
    b->holds.clear();
    Lenders ls = {ref.source};
    std::vector<std::string> pre;
    for (const std::string &f : ref.path) {
      pre.push_back(f);
      ls.push_back(part(ref.source, pre));
    }
    Lenders held = ref.source->lenders;
    if (ref.source->selfLoan)
      addLenders(held, {ref.source->selfLoan});
    if (!held.empty() && !endsEarly(held))
      b->refPlaces = ls;
    addLenders(ls, ref.source->lenders);
    b->lenders = std::move(ls);
    if (ref.mode == "inout") {
      b->isMutable = true;
      // A ref into a `@keeps` value is `@keeps` too: nothing written
      // through it may replace a buffer, so its write back puts back the
      // storage it took (ADR 0103).
      b->keeps = ref.source->keeps;
      // Its buffers may be written where its source's may.
      b->writable = writableValue(*ref.source);
      syntax::NodePtr place = syntax::clone(*ref.place);
      syntax::NodePtr value = syntax::makeNode(NodeKind::Name, n.loc, n.text);
      if (!ref.ctor.empty()) {
        auto app = syntax::makeNode(NodeKind::Apply, n.loc);
        app->add(syntax::makeNode(NodeKind::Name, n.loc, ref.ctor));
        app->add(std::move(value));
        value = std::move(app);
      } else if (!ref.path.empty()) {
        auto f = syntax::makeNode(NodeKind::Field, n.loc, ref.path[0]);
        f->add(std::move(place));
        place = std::move(f);
      }
      auto a = syntax::makeNode(NodeKind::Assign, n.loc);
      a->flags = "writeback";
      a->add(std::move(place));
      a->add(std::move(value));
      writeBack = keep(std::move(a));
    }
  }
  // A closure that writes a capture is threaded through its calls.
  if (auto r = closureRefs_.find(&valueNode);
      r != closureRefs_.end() && !r->second.empty()) {
    b->refs = r->second;
    b->written = closureWritten_[&valueNode];
    b->isMutable = true;
  }
  b->scope = n.kids[4].get();
  b->spec = isSpecLet;
  // A local array has storage of its own, written when `mutable`. A
  // function's result that holds it is copied out to its caller
  // (codegen's arrayResultsToBuffers), so it may be returned.
  if (ownStorage) {
    b->writable = sema::hasModifier(modifiers, "mutable");
    b->frame = true;
    b->elementLoans = b->lenders;
  } else if (BindingPtr of =
                 contract_ || ghost_ ? nullptr : bufferNamed(valueNode)) {
    b->elementLoans = of->elementLoans;
  }
  // A `with_arena`'s arena lends its own memory: it is borrowed from
  // itself, so neither it nor anything allocated in it outlives the
  // `let` (#70).
  if (n.flags == "arena") {
    b->lenders = {b};
    b->writable = true;
    b->arena = true;
  }
  // A value with a `drop` is dropped at every exit from its scope that
  // has not consumed it (#85), as if by a `defer` registered here.
  const Node *bodyNode = n.kids[4].get();
  if (writeBack) {
    bodyNode = keep(writtenBack(*bodyNode, *writeBack, n.text));
    if (!frames_.empty() && frames_.back().tails.count(&n))
      addTails(*bodyNode);
  }
  const Node *drop = nullptr;
  if (ownsSlots) {
    // `#slots b`: what each slot still holds ends here (genSlotsEnd).
    if (isZeros(valueNode))
      b->slotsTaken.insert(&valueNode);
    auto ends = syntax::makeNode(NodeKind::Apply, n.loc);
    ends->flags = "slots";
    ends->add(syntax::makeNode(NodeKind::Name, n.loc, "#slots"));
    ends->add(syntax::makeNode(NodeKind::Name, n.loc, n.text));
    drop = keep(std::move(ends));
  } else if (needsDrop(b)) {
    drop = &dropNode(b, n.loc);
  }
  if (drop) {
    bodyNode = keep(withCleanup(*bodyNode, *drop));
    if (!frames_.empty()) {
      if (frames_.back().tails.count(&n))
        addTails(*bodyNode);
      frames_.back().defers.push_back(drop);
    }
  }
  b->scope = bodyNode; // with its drop, which uses it last
  R body = genExpr(*bodyNode, expected);
  // The array itself, where a slice is expected: the caller views its
  // storage, which ends with this frame (#960). An array result is
  // copied out instead.
  if (body && mlir::isa_and_nonnull<SliceType>(expected) &&
      mlir::isa<ArrayType>(body->type)) {
    const Node *last = bodyNode;
    while (last->kind == NodeKind::Sequence || last->kind == NodeKind::Cleanup)
      last = last->kind == NodeKind::Sequence ? last->kids.back().get()
                                              : last->kids[0].get();
    if (arrayLender(*last, body->value) == b) {
      Lenders l = lendersOf(*bodyNode);
      addLenders(l, {b});
      lent_[bodyNode] = std::move(l);
    }
  }
  if (drop && !frames_.empty())
    frames_.back().defers.pop_back();
  if (body && !consumed(b, n.loc))
    body = std::nullopt;
  if (body && !borrowsEnd(b, n, *bodyNode))
    body = std::nullopt;
  popScope();
  return body;
}

// One quantifier op per bound name, nested, so a later range can mention
// an earlier name: `forall (i in 0..n) (j in 0..i). p`.
R Gen::genQuantifier(const Node &n, size_t index) {
  const Node &binder = *n.kids[index];
  bool innermost = index + 2 == n.kids.size();
  bool isForall = n.text == "forall";
  Location l = loc(binder);

  Type t;
  std::optional<std::pair<TV, TV>> bounds;
  if (binder.kind == NodeKind::RangeBinder) {
    bounds = genRange(*binder.kids[0]);
    if (!bounds)
      return std::nullopt;
    t = bounds->first.type;
  } else if (binder.kind == NodeKind::Binder && !binder.kids.empty() &&
             binder.kids[0]->kind != NodeKind::None) {
    t = types_.resolve(*binder.kids[0]);
    if (!t)
      return std::nullopt;
  } else {
    return fail(binder,
                cat("'", binder.text, "' needs a type or a range, as in (",
                    binder.text, " in 0..n)"));
  }

  // `unit` has one value, so a quantifier over it is its body (#1733).
  if (mlir::isa<mlir::NoneType>(t)) {
    TV only = unit();
    if (!checkFresh(binder.text, binder.loc))
      return std::nullopt;
    pushScope();
    bind(binder.text, only.value, only.type, false);
    R body =
        innermost ? genPredicate(*n.kids.back()) : genQuantifier(n, index + 1);
    popScope();
    return body;
  }

  mlir::Operation *q =
      isForall ? create<contract::ForallOp>(l, b_.getI1Type()).getOperation()
               : create<contract::ExistsOp>(l, b_.getI1Type()).getOperation();
  OpBuilder::InsertionGuard guard(b_);
  Block *block = b_.createBlock(&q->getRegion(0), {}, {t}, {l});
  if (!checkFresh(binder.text, binder.loc))
    return std::nullopt;
  pushScope();
  Value x = block->getArgument(0);
  bind(binder.text, x, t, false);
  // The bound variable's name, for the witness a counterexample to the
  // quantifier shows (#1264).
  q->setAttr("pia.binder", b_.getStringAttr(binder.text));
  ++quantifierDepth_;
  // It ranges over the values the type has, so what a record's `where` and
  // its fields' say of one is part of the range (#2210).
  llvm::SmallVector<Value> facts;
  bool typed = false;
  {
    // The verifier says it of the recursive values in one.
    llvm::SaveAndRestore slices(sliceFacts_, true);
    llvm::SaveAndRestore recs(recs_, Recs::none);
    typed = typeFacts(x, t, facts) && quantifyRecursive(t);
  }
  R inner = !typed      ? R()
            : innermost ? genPredicate(*n.kids.back())
                        : genQuantifier(n, index + 1);
  --quantifierDepth_;
  popScope();
  if (!inner)
    return inner;
  Value body = inner->value;
  if (!facts.empty()) {
    Value holds = allOf(l, facts);
    body = isForall ? implies(l, holds, body)
                    : create<mlir::arith::AndIOp>(l, holds, body).getResult();
  }
  if (bounds) {
    Value inRange = create<mlir::arith::AndIOp>(
        l, cmp(l, CmpPredicate::le, bounds->first.value, x),
        cmp(l, CmpPredicate::lt, x, bounds->second.value));
    body = isForall ? implies(l, inRange, body)
                    : create<mlir::arith::AndIOp>(l, inRange, body).getResult();
  }
  create<contract::YieldOp>(l, body);
  return TV{q->getResult(0), boolType()};
}

bool Gen::within(const Node &root, const Node *n) {
  if (&root == n)
    return true;
  for (const NodePtr &k : root.kids)
    if (k && within(*k, n))
      return true;
  return false;
}

} // namespace pia::irgen
