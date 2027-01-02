// Gen's methods for the module, names and scopes, values, statics' instances.
#include "irgen/Gen.h"
#include "syntax/NamedStates.h"
#include "syntax/Sides.h"

namespace pia::irgen {

mlir::OwningOpRef<mlir::ModuleOp> Gen::run(const Node &program) {
  mlir::OwningOpRef<mlir::ModuleOp> module =
      mlir::ModuleOp::create(mlir::FileLineColLoc::get(file_, 1, 1));
  module_ = *module;
  syntax::numberNodes(program); // for meansSame
  for (const syntax::NodePtr &item : program.kids)
    if (item->kind == NodeKind::ModuleHeader) {
      moduleName_ = item->text;
      types_.setModuleName(moduleName_);
    }
  collectTypeFunctions(program);
  // `result t e` comes with the language (ADR 0028), unless the program
  // brings its own `result`, `Ok` or `Err`.
  // So does `arena`, the type of a `with_arena`'s region (#70), for a
  // program that makes one.
  usesArenas_ = mentions(program, "with_arena");
  std::string prelude;
  if (!definesResult(program))
    prelude += "let result = let (t : type) (e : type) => type | Ok of t | "
               "Err of e\n";
  // The errors of a scope with a `defer?` (ADR 0028): the scope's own,
  // the failed cleanup's, or both, so neither hides the other.
  if ((syntax::containsNode(program, isFallibleDefer) ||
       namesType(program, "cleanup_error") ||
       namesType(program, "cleanup_both")) &&
      !definesItem(program, "cleanup_error"))
    prelude += "let cleanup_both = let (e : type) (c : type) => type "
               "{ error : e; cleanup : c }\n"
               "let cleanup_error = let (e : type) (c : type) => type "
               "| Failed of e | Cleanup of c | Both of cleanup_both e c\n";
  // Tuples (ADR 0112) are the generic records `__pia_tupleN`, made for
  // the arities the program writes.
  for (size_t arity : tupleArities(program)) {
    prelude += cat("let __pia_tuple", arity, " = let");
    for (size_t i = 0; i < arity; ++i)
      prelude += cat(" (t", i, " : type)");
    prelude += " => type {";
    for (size_t i = 0; i < arity; ++i)
      prelude += cat((i ? "; _" : " _"), i, " : t", i);
    prelude += " }\n";
  }
  if (usesArenas_ && !definesItem(program, "arena"))
    prelude += "let arena = type { mem : [u8]; used : usize }\n";
  // A spread placed on the GPU (ADR 0068, step 3) evaluates to
  // `result unit gpu_error`, the error set placement adds.
  usesGpu_ = placesOnGpu(program);
  // So does a program that only names the type, as an importer of a
  // module that places a spread does through that module's interface.
  if ((usesGpu_ || namesType(program, "gpu_error")) &&
      !definesItem(program, "gpu_error"))
    prelude += "let gpu_error = type | Gpu_unavailable | Gpu_out_of_memory "
               "| Gpu_fault | Gpu_timeout\n";
  if (!prelude.empty()) {
    syntax::Diagnostics ignored;
    prelude_ = syntax::parseProgram(prelude, ignored);
    if (prelude_)
      sema::defineTypeItems(*prelude_, types_, diags_);
  }
  if (usesGpu_) {
    // The run's status, 0 or a Gpu.error in its order, as the result.
    syntax::Diagnostics ignored;
    gpuPrelude_ = syntax::parseProgram(
        "let __pia_gpu_result (__pia_gpu_s : i32) : result unit gpu_error "
        "= if __pia_gpu_s = 0 then Ok () "
        "else if __pia_gpu_s = 1 then Err Gpu_unavailable "
        "else if __pia_gpu_s = 2 then Err Gpu_out_of_memory "
        "else if __pia_gpu_s = 4 then Err Gpu_timeout "
        "else Err Gpu_fault\n"
        "let __pia_gpu_ok (__pia_gpu_s : i32) : bool = __pia_gpu_s = 0\n",
        ignored);
  }
  sigs_ = sema::collectSignatures(program, types_, diags_);
  if (diags_.hasErrors())
    return nullptr;
  hiding_ = sema::typesThatHideLoans(sigs_, types_);
  collectLinear(program);
  collectSealed(program);
  collectSides(program);
  collectSecret(program);
  collectCrossing(program);
  collectConstants(program);
  collectEmbeds(program);
  if (diags_.hasErrors())
    return nullptr;
  // Higher-order functions are called only through specialisations.
  for (auto it = sigs_.begin(); it != sigs_.end();) {
    if (!it->second.isHigherOrder()) {
      ++it;
      continue;
    }
    if (!it->second.adapter.empty())
      diags_.error(it->second.item->loc,
                   cat("'", it->second.source(),
                       "' takes a function, and "
                       "an adapter's function cannot yet (ADR 0044)"));
    // C keeps the function it is given, so a foreign function takes a
    // reference, whose arrow is a distinct type (ADR 0071, step 3).
    std::string symbol;
    if (it->second.item && it->second.item->kids.size() > 3 &&
        externSymbol(*it->second.item->kids[3], symbol))
      diags_.error(it->second.item->loc,
                   cat("the foreign function '", it->second.source(),
                       "' takes a function, which C holds as a function "
                       "pointer: name its arrow as a type, as in 'let step "
                       "= type (x : i32) -> i32', and take a 'step' "
                       "(ADR 0071)"));
    for (const syntax::NodePtr &p : it->second.item->kids[0]->kids)
      if (sema::isFunctionParam(*p))
        for (const Node *d : arrowOf(*p->kids[0]->kids[1]).domains)
          if (takesUnit(*d))
            diags_.error(d->loc,
                         cat("the function '", p->text, "' of '",
                             it->second.source(),
                             "' takes unit, which no function's parameter "
                             "is: a function that takes nothing has type "
                             "'() -> t'"));
    hofs_[it->second.source()].push_back(std::move(it->second));
    it = sigs_.erase(it);
  }
  if (diags_.hasErrors())
    return nullptr;
  std::map<const Node *, std::string> symbolOf;
  for (auto &[symbol, sig] : sigs_) {
    symbolOf[sig.item] = symbol;
    if (sig.adapter.empty())
      overloads_[sig.source()].push_back(symbol);
    if (frameFunction(sig))
      overloads_[cat("#", sig.source())].push_back(symbol);
  }
  // `Function`, the concept of function values (ADR 0044, section 4),
  // comes with the language, unless the program brings its own.
  // So do `Sendable` and `Shareable`, which a type's fields decide (#75).
  std::string known;
  if (mentions(program, "Function") && !definesItem(program, "Function"))
    known += "let meta Function (f : type) (a : type) (r : type) : concept = "
             "sig\n"
             "  let apply : (g : f) -> (x : a) -> r\n"
             "end\n";
  for (const char *c : {"Sendable", "Shareable"})
    if (mentions(program, c) && !definesItem(program, c)) {
      known += cat("let meta ", c, " (t : type) : concept = sig end\n");
      fieldConcepts_.insert(c);
    }
  if (!known.empty()) {
    syntax::Diagnostics ignored;
    knownConcepts_ = syntax::parseProgram(known, ignored);
  }
  collectConcepts(program);
  if (diags_.hasErrors())
    return nullptr;
  for (const syntax::NodePtr &item : program.kids)
    if ((item->kind == NodeKind::LetItem && item->kids.size() > 3 &&
         item->kids[3]->kind == NodeKind::TypeValue) ||
        sema::isGenericTypeItem(*item))
      typeItems_.emplace_back(item->text, item.get());
  checkModule(program);
  if (diags_.hasErrors())
    return nullptr;
  checkGenericOverloads();
  checkPreconditionOverloads();
  checkDrops();
  if (diags_.hasErrors())
    return nullptr;
  std::vector<const sema::FuncSig *> generics;
  for (const syntax::NodePtr &item : program.kids)
    if (auto it = symbolOf.find(item.get()); it != symbolOf.end())
      if (sigs_.at(it->second).isGeneric() && !isTheoryFact(*item))
        generics.push_back(&sigs_.at(it->second));
  nameStandIns(generics);
  // Each generic body is checked once, at its definition, against what
  // its constraints promise (ADR 0034, "Definition check"). The file's own
  // generics are checked with every imported one already checked, whose
  // proofs then discharge the calls they make at stand-ins; so piac lets
  // imports wait for an instance only in a file with no generics of its
  // own (#1803).
  bool ownGenerics = llvm::any_of(generics, [&](const sema::FuncSig *g) {
    return fromModule(*g->item).empty();
  });
  bool importsOnUse =
      options_.checkImportsOnUse ||
      (options_.checkImportsOnUseWithoutGenerics && !ownGenerics);
  for (const syntax::NodePtr &item : program.kids)
    if (auto it = symbolOf.find(item.get()); it != symbolOf.end())
      if (sigs_.at(it->second).isGeneric() && !isTheoryFact(*item) &&
          mayBeSelected(sigs_.at(it->second))) {
        if (importsOnUse && !fromModule(*item).empty())
          uncheckedImports_[sigs_.at(it->second).name].push_back(it->second);
        else
          checkDefinition(it->second);
      }
  for (auto &[req, key, symbol] : genericInterfaceChecks_)
    checkGenericInterface(*req, key, sigs_.at(symbol));
  if (diags_.hasErrors())
    return nullptr;
  // Each higher-order function is proved once too, with its function
  // parameters abstract (ADR 0044, step 6). Callees first, so that the
  // specialisation of one another calls, made at the caller's stand-in,
  // is discharged by the callee's proof rather than proved again. Not by
  // position: the functions of an imported module all sit at its import.
  std::vector<std::pair<const sema::FuncSig *, std::string>> perInstance;
  for (sema::FuncSig *h : hofsCalleesFirst())
    if (std::string why = proveOnce(*h);
        !why.empty() && fromModule(*h->item).empty())
      perInstance.emplace_back(h, std::move(why));
  for (const syntax::NodePtr &item : program.kids) {
    if (auto it = symbolOf.find(item.get()); it != symbolOf.end())
      genFunction(it->second);
    if (item->kind == NodeKind::Adapter)
      for (size_t i = 1; i < item->kids.size(); ++i)
        if (auto it = symbolOf.find(item->kids[i].get()); it != symbolOf.end())
          genFunction(it->second);
  }
  // Each instance of a generic function is generated once, after the
  // function that first used it; an instance may use further instances.
  while (!diags_.hasErrors() && !pendingInstances_.empty()) {
    std::string key = pendingInstances_.front();
    pendingInstances_.pop_front();
    if (llvm::StringRef(key).starts_with(kDefinition))
      checkDefinition(key.substr(std::strlen(kDefinition)));
    else {
      // The generic's name, as the instance's `pia.instance_of` has it.
      auto generic =
          uncheckedImports_.find(llvm::StringRef(key).split('<').first.str());
      if (generic != uncheckedImports_.end()) {
        std::vector<std::string> symbols = std::move(generic->second);
        uncheckedImports_.erase(generic);
        for (const std::string &symbol : symbols)
          checkDefinition(symbol);
      }
      checkCompares(key);
      genFunction(key);
    }
  }
  // An instance made outside that queue, as a higher-order function's
  // specialisation is, still needs its imported generic checked, so that
  // the generic's proof discharges it (#1803).
  for (bool more = true; more && !diags_.hasErrors();) {
    more = false;
    std::vector<std::string> reached;
    module_.walk([&](mlir::func::FuncOp fn) {
      if (auto of = fn->getAttrOfType<mlir::StringAttr>("pia.instance_of"))
        if (uncheckedImports_.contains(of.getValue().str()))
          reached.push_back(of.getValue().str());
    });
    for (const std::string &name : reached) {
      auto generic = uncheckedImports_.find(name);
      if (generic == uncheckedImports_.end())
        continue;
      std::vector<std::string> symbols = std::move(generic->second);
      uncheckedImports_.erase(generic);
      for (const std::string &symbol : symbols)
        checkDefinition(symbol);
      more = true;
    }
    while (!diags_.hasErrors() && !pendingInstances_.empty()) {
      std::string key = pendingInstances_.front();
      pendingInstances_.pop_front();
      if (llvm::StringRef(key).starts_with(kDefinition))
        checkDefinition(key.substr(std::strlen(kDefinition)));
      else {
        checkCompares(key);
        genFunction(key);
      }
    }
  }
  if (diags_.hasErrors())
    return nullptr;
  // A function with no proof at its definition, only at its instances, is
  // proved nowhere here when nothing calls it, so the report names it
  // (#2288). One with a value parameter is named either way (see
  // checkDefinition).
  auto called = [&](const sema::FuncSig &g) {
    // `f<u8>`, or a higher-order function at what it is given, `f[g]`.
    return llvm::any_of(llvm::StringRef("<["), [&](char open) {
      std::string made = g.name + open;
      auto it = sigs_.lower_bound(made);
      return it != sigs_.end() && llvm::StringRef(it->first).starts_with(made);
    });
  };
  for (const sema::FuncSig *g : generics)
    if (!g->valueParams.empty() && fromModule(*g->item).empty() &&
        !g->literalResult)
      perInstance.emplace_back(g, onlyInstanceKnows(*g));
  for (const auto &[g, why] : perInstance) {
    // A function is made for each literal it is given, which needs no note.
    bool values = !llvm::all_of(g->valueParams, sema::isLiteralParam);
    bool literal = !values && !g->valueParams.empty();
    if (bool used = called(*g); !used || values)
      notParametric(*g, cat(why, used      ? ""
                                 : literal ? ", and nothing here gives it one"
                                           : ", and nothing here calls it"));
  }
  // A state of cells that nothing uses is checked too.
  if (options_.moduleState)
    for (const auto &[name, c] : options_.moduleState->cells)
      if (c.module.empty())
        cellsStart(c);
  if (diags_.hasErrors())
    return nullptr;
  checkOneTask(program);
  checkBlocking(program);
  checkLocked(program);
  checkAcquires(program);
  checkShared(program);
  for (auto f : module_.getOps<mlir::func::FuncOp>())
    if (!f->hasAttr("pia.generic_proof")) {
      checkMigrates(program, f);
      checkSides(program, f);
    }
  checkSecrets(program);
  markSecretHolders();
  checkGenerators(program);
  checkPacked();
  resolveCosts();
  resolveStacks();
  if (diags_.hasErrors())
    return nullptr;
  checkGhosts();
  checkAxioms();
  checkModels();
  checkRefutable();
  if (diags_.hasErrors())
    return nullptr;
  // An exported generic's proof is trusted by every importer, which
  // instantiates the definition without proving it again (ADR 0039), so
  // the verifier must fail it here rather than fall back to the
  // instances this module happens to make (#1338).
  for (auto f : module_.getOps<mlir::func::FuncOp>())
    if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
      if (exportedGenerics_.count(g.getValue().str()) &&
          !f->hasAttr("pia.generic_imported"))
        f->setAttr("pia.exported_proof", b_.getUnitAttr());
  // The generics proved only at their instances, for the report.
  if (!notParametric_.empty()) {
    llvm::SmallVector<mlir::Attribute> notes;
    for (const NotParametric &n : notParametric_)
      notes.push_back(
          b_.getStringAttr(cat(n.where, "\t", n.generic, "\t", n.why)));
    (*module)->setAttr("pia.not_parametric", b_.getArrayAttr(notes));
  }
  // The type parameters as written that stand-ins of other names are for,
  // which the report writes instead.
  if (!standInFor_.empty()) {
    llvm::SmallVector<mlir::NamedAttribute> written;
    for (const auto &[standIn, param] : standInFor_)
      written.push_back(b_.getNamedAttr(standIn, b_.getStringAttr(param)));
    (*module)->setAttr("pia.stand_ins", b_.getDictionaryAttr(written));
  }
  // With -g, each box over a concept and the types the module packs in
  // it, by descriptor, so the debugger is shown what a box holds
  // (src/codegen/DebugInfo.cpp).
  if (!debugBoxes_.empty()) {
    llvm::SmallVector<mlir::NamedAttribute> boxes;
    for (auto &[box, held] : debugBoxes_)
      boxes.push_back(b_.getNamedAttr(box, b_.getArrayAttr(held)));
    (*module)->setAttr("pia.debug_boxes", b_.getDictionaryAttr(boxes));
  }
  declareDatatypes();
  askGuards(*module);
  if (mlir::failed(mlir::verify(*module)))
    return nullptr;
  if (!leftKeptOpen())
    checkStores(program);
  if (diags_.hasErrors())
    return nullptr;
  // What asks who may hold memory has its answer by now.
  module->walk([](contract::WritableOp w) { w->setOperands({}); });
  return module;
}

// A pia.datatype for each recursive variant made (ADR 0047), first in
// the module: its constructors in tag order and their payload types. One
// that a quantifier ranges over has `pia.wheres` too (quantifyRecursive).
void Gen::declareDatatypes() {
  OpBuilder::InsertionGuard guard(b_);
  b_.setInsertionPointToStart(module_.getBody());
  for (Type t : types_.datatypes()) {
    auto rec = mlir::cast<RecType>(t);
    llvm::SmallVector<mlir::Attribute> names, payloads;
    for (const sema::Ctor *c : types_.ctorsOf(rec)) {
      names.push_back(b_.getStringAttr(c->name));
      payloads.push_back(
          mlir::TypeAttr::get(c->payload ? c->payload : b_.getNoneType()));
    }
    auto d =
        create<DatatypeOp>(module_.getLoc(), b_.getStringAttr(rec.getName()),
                           b_.getArrayAttr(names), b_.getArrayAttr(payloads));
    if (!quantifiedRecs_.contains(rec.getName().str()))
      continue;
    // Each constructor's `where` functions, or "" for one with none.
    for (bool own : {false, true}) {
      llvm::SmallVector<mlir::Attribute> wheres;
      for (const sema::Ctor *c : types_.ctorsOf(rec)) {
        std::string where = whereOf(rec, *c, own);
        if (!module_.lookupSymbol<mlir::func::FuncOp>(where))
          where.clear();
        wheres.push_back(b_.getStringAttr(where));
      }
      d->setAttr(own ? "pia.owns" : "pia.wheres", b_.getArrayAttr(wheres));
    }
  }
}

// A definition an import brought in with its body is at the import, but
// its code is where it was written, in its own file, so a debugger steps
// through it there (#928).
Location Gen::loc(const syntax::SourceLoc &l) {
  if (const syntax::SourceOrigin *o = syntax::sourceOrigin(l.origin))
    return mlir::FileLineColLoc::get(b_.getStringAttr(o->file), o->line,
                                     o->column);
  return mlir::FileLineColLoc::get(file_, l.line, l.column);
}

R Gen::fail(const Node &n, std::string message) {
  diags_.error(n.loc, std::move(message));
  return std::nullopt;
}

// `v` as an argument: `()`, which has no value, is one that
// ScalarizeRecords drops from the call (#1831).
Value Gen::argument(const TV &v, const Node &n) {
  if (v.value || !isUnit(v.type))
    return v.value;
  return create<ErasedOp>(loc(n), unitType());
}

void Gen::setStaticSpans(mlir::func::FuncOp fn, const std::string &name) {
  auto spans = staticSpans_.find(name);
  if (spans == staticSpans_.end())
    return;
  llvm::SmallVector<mlir::Attribute> lines;
  for (const std::string &span : spans->second)
    lines.push_back(b_.getStringAttr(span));
  fn->setAttr("pia.static_spans", b_.getArrayAttr(lines));
}

// The lines `p` spans in its file, as "file:first:last".
std::string Gen::spanOf(const Node &p) {
  uint32_t lo = UINT32_MAX, hi = 0;
  std::string file;
  syntax::preorder(p, [&](const Node &n) {
    auto l = mlir::dyn_cast<mlir::FileLineColLoc>(loc(n));
    if (!l)
      return true;
    if (file.empty())
      file = l.getFilename().str();
    if (l.getFilename() == file) {
      lo = std::min(lo, l.getLine());
      hi = std::max(hi, l.getLine());
    }
    return true;
  });
  if (file.empty())
    return "";
  std::string out = file;
  out.append(":")
      .append(std::to_string(lo))
      .append(":")
      .append(std::to_string(hi));
  return out;
}

bool Gen::hasCodeLeaf(Type t) {
  if (isSpecScalar(t))
    return false;
  if (auto r = mlir::dyn_cast<RecordType>(t))
    return llvm::any_of(r.getFieldTypes(), hasCodeLeaf);
  return true;
}

Type Gen::specInElement(Type e) {
  if (!hasCodeLeaf(e))
    return sema::specOnlyPart(e);
  if (auto r = mlir::dyn_cast<RecordType>(e))
    for (Type f : r.getFieldTypes()) {
      // A buffer in an element is a buffer of buffers, one per field of
      // its elements, so a spec-only field of those is erased as well
      // (#1325): only a wholly spec-only element is not.
      if (mlir::isa<ArrayType, SliceType>(f))
        if (Type x = specInBuffer(f))
          return x;
      // A record of only spec state is spec-only fields of the element's own
      // (#1985).
      if (mlir::isa<RecordType>(f) && hasCodeLeaf(f))
        if (Type x = specInElement(f))
          return x;
    }
  return {};
}

Type Gen::specInBuffer(Type t) {
  if (!t)
    return {};
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return specInElement(a.getElementType());
  if (auto sl = mlir::dyn_cast<SliceType>(t))
    return specInElement(sl.getElementType());
  // A spec field is spec state of its own (ADR 0058).
  if (auto r = mlir::dyn_cast<RecordType>(t))
    for (auto [i, f] : llvm::enumerate(r.getFieldTypes()))
      if (!r.isSpecField(i))
        if (Type x = specInBuffer(f))
          return x;
  return {};
}

std::string Gen::specInBufferMessage(Type t) {
  return cat("type ", typeName(t),
             ", whose buffer elements hold the "
             "spec-only type ",
             typeName(specInBuffer(t)),
             "; spec-only state "
             "can be a parameter, a local, a record field or a field of a "
             "buffer's records, but not a whole element of a buffer (ADR "
             "0041)");
}

// Why `t`, which is or holds the spec-only `part`, cannot be in code:
// "the spec-only type real; ..." or "type summary, which holds ...".
std::string Gen::specOnlyMessage(Type t) {
  Type part = sema::specOnlyPart(t);
  std::string what = t == part ? cat("the spec-only type ", typeName(part))
                               : cat("type ", typeName(t),
                                     ", which holds the spec-only "
                                     "type ",
                                     typeName(part));
  std::string who =
      mlir::isa<SortType>(part) ? "a theory's sorts" : "int and real";
  return cat(what, "; ", who,
             " can be used only in spec functions, "
             "lemmas, contracts and quantifiers, not in code (ADR 0036)");
}

// Why code cannot read the spec binding `b` (ADR 0058).
std::string Gen::specReadMessage(const Binding &b) {
  // Only a state of another module has a dot in its name and is spec state.
  if (auto [module, state] = llvm::StringRef(b.name).rsplit('.');
      !state.empty())
    return cat("'", state.str(), "' is a state of the module ", module.str(),
               ", which only contracts, loop invariants, asserts, lemma calls "
               "and spec parameters may read here; code calls a function of "
               "that module that returns what it needs (ADR 0144)");
  return cat("'", b.name,
             "' is spec state, which code may write but not "
             "read: only contracts, loop invariants, asserts, lemma calls and "
             "spec parameters may read it, so that codegen can erase it "
             "(ADR 0058)");
}

// The smallest range type holding both.
IntType Gen::join(IntType a, IntType b) {
  llvm::APInt alo = widen(a.getLo()), blo = widen(b.getLo());
  llvm::APInt ahi = widen(a.getHi()), bhi = widen(b.getHi());
  return IntType::get(&ctx_, alo.slt(blo) ? alo : blo,
                      ahi.sgt(bhi) ? ahi : bhi);
}

// Converts `v` to `target`: integers convert between range types
// (narrowing becomes a proof obligation); other types must match.
R Gen::coerce(const TV &v, Type target, const Node &at) {
  // A bare arrow's place, such as `option (u8 -> u8)`'s payload, has the
  // machine type of every arrow of its shape, contracted or not, so it
  // takes only a reference known to have no contract (ADR 0071).
  if (mlir::isa<mlir::FunctionType>(target) && !referenceSelf_.count(&at) &&
      !bareReference(at))
    return fail(at, "this place holds a function reference of no "
                    "contract, so it takes a function's name or another "
                    "such reference; a reference with a contract goes in "
                    "a distinct arrow type (ADR 0071)");
  if (v.type == target)
    return v;
  // A ref reads through where its value is wanted (ADR 0103).
  if (isRefType(v.type) && target &&
      elementType(mlir::cast<RecordType>(v.type).getFieldTypes()[0]) == target)
    return readRef(at, v);
  // So does a spot from `entry m k ?`, where its found value is wanted.
  if (target && !isSpotType(target) && boundSpot(at, v.type))
    return readRef(at, v);
  // An array passes as a slice of all of it.
  if (auto a = mlir::dyn_cast<ArrayType>(v.type))
    if (auto sl = mlir::dyn_cast<SliceType>(target))
      if (a.getElementType() == sl.getElementType()) {
        Location l = loc(at);
        Value lo = create<mlir::arith::ConstantIndexOp>(l, 0);
        Value hi = create<mlir::arith::ConstantIndexOp>(
            l, static_cast<int64_t>(a.getLength()));
        // A slice of a local array's own storage points into this
        // frame, so it is lent from the array (#960).
        if (BindingPtr b = arrayLender(at, v.value)) {
          addLenders(lent_[&at], {b});
          lentTypes_.insert(target.getAsOpaquePointer());
        }
        return TV{create<SliceOp>(l, sl, v.value, lo, hi), target};
      }
  // A literal of as many bytes is an array of them.
  if (auto a = mlir::dyn_cast<ArrayType>(target);
      a && isByte(a.getElementType()))
    if (std::optional<std::string> t = literalBytes(v.value)) {
      if (t->size() != a.getLength())
        return fail(at,
                    cat("this string literal is ", plural(t->size(), "byte"),
                        ", and ", typeName(a), " holds ", a.getLength()));
      return TV{
          create<ConstArrayOp>(loc(at), a, byteValues(*t), mlir::StringAttr())
              .getResult(),
          a};
    }
  // Every integer is an `int` (ADR 0036): the conversion is exact.
  if (mlir::isa<IntType>(v.type) && mlir::isa<UnboundedIntType>(target))
    return TV{create<ExactConvertOp>(loc(at), target, v.value), target};
  if (mlir::isa<IntType>(v.type) && mlir::isa<IntType>(target)) {
    Value c =
        create<ConvertOp>(loc(at), target, v.value,
                          OverflowModeAttr::get(&ctx_, OverflowMode::proof));
    return TV{c, target};
  }
  if (inErrorSet(v.type, target))
    return widenError(v, target, at);
  return fail(at,
              cat("expected ", typeName(target), ", found ", typeName(v.type)));
}

// Whether `member` is one of the variants of the error set `set`, or a
// smaller error set all of whose variants are.
bool Gen::inErrorSet(Type member, Type set) const {
  if (member == set)
    return false;
  const std::vector<Type> *ms = types_.unionMembers(set);
  if (!ms)
    return false;
  auto in = [&](Type m) {
    return std::find(ms->begin(), ms->end(), m) != ms->end();
  };
  if (const std::vector<Type> *mine = types_.unionMembers(member))
    return std::all_of(mine->begin(), mine->end(), in);
  return in(member);
}

// A value of a member variant as a value of the error set: its
// constructors are a block of the set's, so its tag moves up by where the
// block starts, and its payload fields carry over. A smaller error set
// is several such blocks, each moving up by its own amount, so its tag
// is chosen by which block it falls in.
R Gen::widenError(const TV &v, Type set, const Node &at) {
  Location l = loc(at);
  auto from = mlir::cast<RecordType>(v.type);
  auto to = mlir::cast<RecordType>(set);
  // Runs of the source's constructors that move up by the same amount:
  // (first source tag, amount).
  std::vector<std::pair<uint64_t, uint64_t>> blocks;
  for (const sema::Ctor *c : types_.ctorsOf(v.type)) {
    const sema::Ctor *there = types_.ctorIn(c->name, set);
    if (!there || there->tag < c->tag)
      return fail(at, "internal error in an error set");
    uint64_t by = there->tag - c->tag;
    if (blocks.empty() || blocks.back().second != by)
      blocks.emplace_back(c->tag, by);
  }
  if (blocks.empty())
    return fail(at, "internal error in an error set");
  Type ft = from.getFieldTypes()[*from.fieldIndex("tag")];
  Type tt = to.getFieldTypes()[*to.fieldIndex("tag")];
  Value tag = create<FieldOp>(l, ft, v.value, b_.getStringAttr("tag"));
  auto mode = OverflowModeAttr::get(&ctx_, OverflowMode::proof);
  tag = create<ConvertOp>(l, tt, tag, mode);
  auto constant = [&](uint64_t k) -> Value {
    return create<ConstantOp>(
        l, tt,
        b_.getIntegerAttr(b_.getIntegerType(kWidth), llvm::APInt(kWidth, k)));
  };
  auto moved = [&](uint64_t by) -> Value {
    return by ? create<AddOp>(l, tt, tag, constant(by), mode) : tag;
  };
  // From the last block back: below the next block's start, this
  // block's amount; otherwise whatever the later blocks choose.
  Value widened = moved(blocks.back().second);
  for (size_t i = blocks.size() - 1; i-- > 0;) {
    Value below = cmp(l, CmpPredicate::lt, tag, constant(blocks[i + 1].first));
    auto thenBlock = std::make_unique<Block>();
    auto elseBlock = std::make_unique<Block>();
    {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToEnd(thenBlock.get());
      create<mlir::scf::YieldOp>(l, mlir::ValueRange{moved(blocks[i].second)});
      b_.setInsertionPointToEnd(elseBlock.get());
      create<mlir::scf::YieldOp>(l, mlir::ValueRange{widened});
    }
    widened = makeIf(l, mlir::TypeRange{tt}, below, std::move(thenBlock),
                     std::move(elseBlock))
                  .getResult(0);
  }
  tag = widened;
  llvm::SmallVector<Value> fields;
  for (auto [name, t] : llvm::zip(to.getFieldNames(), to.getFieldTypes())) {
    if (name.getValue() == "tag") {
      fields.push_back(tag);
    } else if (from.fieldIndex(name.getValue())) {
      fields.push_back(create<FieldOp>(l, t, v.value, name));
    } else {
      Value d = defaultValue(l, t);
      if (!d)
        return fail(at, cat("cannot build a value of ", typeName(t),
                            " for an unused payload"));
      fields.push_back(d);
    }
  }
  return TV{create<RecordOp>(l, to, fields).getResult(), set};
}

Value Gen::implies(Location l, Value a, Value c) {
  Value notA = create<mlir::arith::XOrIOp>(l, a, boolConst(l, true));
  return create<mlir::arith::OrIOp>(l, notA, c);
}

Value Gen::cmp(Location l, CmpPredicate p, Value a, Value c) {
  return create<CmpOp>(l, b_.getI1Type(), CmpPredicateAttr::get(&ctx_, p), a,
                       c);
}

// A `for` loop's bound as an index, which may be negative when its type
// is signed.
Value Gen::loopBound(Location l, Value v) {
  auto op = create<ToIndexOp>(l, b_.getIndexType(), v);
  if (mlir::cast<IntType>(v.getType()).isSigned())
    op.setLoopBound(true);
  return op;
}

BindingPtr Gen::bind(const std::string &name, Value v, Type t, bool isMutable) {
  auto b = std::make_shared<Binding>();
  b->name = name;
  b->value = v;
  b->type = t;
  b->isMutable = isMutable;
  b->loopDepth = loopDepth_;
  scopes_.back()[name] = b;
  if (!probe_.empty() && name == probe_)
    probed_ = t;
  return b;
}

// Whether `sig` is one piac declared over a generator's frame.
bool Gen::frameFunction(const sema::FuncSig &sig) {
  return sig.item &&
         llvm::StringRef(sig.item->flags).contains(irgen::kFrameFunction);
}

// Whether `name` is a function a binding may not reuse: in code from
// another module, one of that module's (#870), since the importer's own
// names are not in scope where the code was written.
bool Gen::ownFunction(const std::string &name) {
  if (adlModule_.empty() || name.find('.') != std::string::npos) {
    auto it = overloads_.find(name);
    return it != overloads_.end() &&
           !llvm::all_of(it->second, [&](const std::string &symbol) {
             auto s = sigs_.find(symbol);
             return s != sigs_.end() && frameFunction(s->second);
           });
  }
  return overloads_.count(cat(adlModule_, ".", name));
}

// Whether some concept requires a function named `name`.
bool Gen::isRequirementName(const std::string &name) {
  return requirementIndex().names.contains(name);
}

// A concept's requirements never change once it is in concepts_, and
// each write to concepts_ marks the index stale; its size is checked too.
const Gen::RequirementIndex &Gen::requirementIndex() {
  RequirementIndex &x = requirementIndex_;
  if (x.any && x.built == concepts_.size())
    return x;
  x = RequirementIndex{concepts_.size(), true, {}, {}};
  for (const auto &[cname, c] : concepts_) {
    if (!c || c->kids.size() <= 3)
      continue;
    llvm::StringRef module = llvm::StringRef(cname).rsplit('.').first;
    for (const syntax::NodePtr &r : c->kids[3]->kids) {
      if (r->kind != NodeKind::SigInclude)
        x.names.insert(r->text);
      if (r->kind == NodeKind::SigVal && module != cname) {
        std::vector<std::string> &ms = x.modules[r->text];
        if (ms.empty() || ms.back() != module)
          ms.push_back(module.str());
      }
    }
  }
  return x;
}

// Pia has no shadowing (ADR 0022): a binding written in the source may not
// reuse the name of a local in scope, a function, a type or a core
// builtin. Names a quote binds carry a `#` and are always fresh.
bool Gen::checkFresh(const std::string &name, syntax::SourceLoc at) {
  if (name.find('#') != std::string::npos)
    return true;
  std::string what;
  if (lookup(name))
    what = "a local of the same name";
  else if (ownFunction(name))
    what = cat("the function '", name, "'");
  // The program's own constants and types are not in scope in imported
  // code, whose module names its own with their path.
  else if (!adlModule_.empty() && adlModule_ != moduleName_ &&
           !types_.builtin(name) && !sema::isCoreBuiltin(name))
    return true;
  else if (consts_.contains(name) || texts_.contains(name))
    what = cat("the constant '", name, "'");
  else if (embeds_.count(name))
    what = cat("the embedded blob '", name, "'");
  else if (types_.isCtorName(name))
    what = cat("the constructor '", name, "'");
  else if (types_.named(name) || types_.builtin(name))
    what = cat("the type '", name, "'");
  else if (sema::isCoreBuiltin(name))
    what = "a core builtin";
  else
    return true;
  diags_.error(at, cat("'", name, "' shadows ", what,
                       "; Pia does not allow shadowing (ADR 0022), so "
                       "rename it to ",
                       primed(name)));
  return false;
}

// The first of `x'`, `x''`, ... that nothing in scope uses.
std::string Gen::primed(const std::string &name) {
  std::string p = cat(name, "'");
  while (lookup(p) || overloads_.count(p) || consts_.count(p) ||
         texts_.contains(p) || embeds_.contains(p) || types_.named(p))
    p += "'";
  return p;
}

BindingPtr Gen::lookup(const std::string &name) {
  for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
    auto found = it->find(name);
    if (found != it->end())
      return found->second;
  }
  return nullptr;
}

// The mutable locals that the given subtrees assign, in name order. These
// become `scf.if` results and loop-carried values.
std::vector<BindingPtr>
Gen::carried(std::initializer_list<const Node *> nodes) {
  std::set<std::string> names;
  Pending pending;
  for (const Node *n : nodes)
    if (n)
      collectWrites(*n, names, pending);
  resolve(pending, names);
  std::vector<BindingPtr> out;
  for (const std::string &name : names) {
    BindingPtr b = lookup(name);
    if (b && b->isMutable && !mlir::isa<ArrayType, SliceType>(b->type))
      out.push_back(b);
  }
  // What a function with a cost clause has spent changes in any loop and
  // at any call (ADR 0062). A contract never runs and spends nothing, so
  // its `if`s leave the counter alone: carried through an `if` inside a
  // quantifier, the counter would be rebound to a value of that region
  // and read outside it (#1348).
  if (!contract_ && !ghost_)
    for (const Counter &k : costs_)
      out.push_back(k.spent);
  return out;
}

// The variables that call `n` passes at `positions`: `f g.small` rebinds `g`.
static void argumentsAt(const Node &n, const std::vector<size_t> &positions,
                        std::set<std::string> &out) {
  for (size_t i : positions) {
    if (i + 1 >= n.kids.size())
      continue;
    const Node *a = n.kids[i + 1].get();
    while (a->kind == NodeKind::Field && !a->kids.empty())
      a = a->kids[0].get();
    if (a->kind == NodeKind::Name)
      out.insert(a->text);
  }
}

void Gen::resolve(const Pending &pending, std::set<std::string> &out) {
  for (const auto &[name, calls] : pending.calls)
    if (BindingPtr f = lookup(name))
      for (const Node *n : calls) {
        const sema::FuncSig *apply = applyFor(f->type, n->kids.size() - 1);
        if (!apply)
          continue;
        std::vector<size_t> through;
        // Its first parameter is the closure.
        for (size_t i : threaded(*apply))
          if (i)
            through.push_back(i - 1);
        argumentsAt(*n, through, out);
      }
  for (const std::string &name : pending.refMaps)
    if (BindingPtr b = lookup(name); b && b->refMap)
      out.insert(b->refMap->text);
  for (const std::string &name : pending.closures)
    if (BindingPtr b = lookup(name); b && !b->refs.empty()) {
      out.insert(name);
      for (auto &[field, target] : b->refs)
        out.insert(target->name);
    }
}

// The parameters of `lam` that it says it writes. `carried` drops buffers.
static std::vector<size_t> threadedByLambda(const Node &lam) {
  std::vector<size_t> out;
  size_t at = 0;
  for (const syntax::NodePtr &p : lam.kids) {
    if (p->kind != NodeKind::LParam)
      continue;
    const Node *annot = p->kids.size() > 1 ? p->kids[1].get() : nullptr;
    if (annot && annot->kind == NodeKind::Annot && !annot->kids.empty()) {
      // A type parameter is deduced, so a call passes nothing for it.
      if (annot->kids.size() > 1 && annot->kids[1]->kind == NodeKind::TypeKind)
        continue;
      const std::string &mods = annot->kids[0]->text;
      if (sema::hasModifier(mods, "inout") || sema::hasModifier(mods, "out"))
        out.push_back(at);
    }
    ++at;
  }
  return out;
}

// The locals that `root` assigns (`collectAssigned`); the containers
// that `m.[k] <- y`, and `r <- y` through a ref or spot bound from one,
// write in `root`: each is a call that rebinds the container (ADR 0103);
// and the variables passed to a threaded parameter of a call, which the
// call rebinds (`threaded`). One walk for all three, since `carried` runs
// at every `if` and loop and so walks nested code once per level.
void Gen::collectWrites(const Node &root, std::set<std::string> &out,
                        Pending &pending) {
  // Refs and spots bound inside `root`, not bound yet, by their
  // containers: names are never shadowed, so one map serves. A node is
  // seen before its kids, so a binding before the writes in its body.
  std::map<std::string, std::string> inner;
  // Each callee's threaded positions, found once per walk.
  std::map<std::string, std::vector<size_t>> byCallee;
  // A lambda bound inside `root` is no function yet: its own parameters say
  // what a call of it threads (#2125).
  std::map<std::string, std::vector<size_t>> lambdas;
  // Its own stack: an operand can be a chain of thousands of operators.
  std::vector<const Node *> todo{&root};
  while (!todo.empty()) {
    const Node &n = *todo.back();
    todo.pop_back();
    for (const syntax::NodePtr &k : n.kids)
      todo.push_back(k.get());
    if (n.kind == NodeKind::Apply && !n.kids.empty()) {
      collectCall(n, byCallee, out, pending);
      if (n.kids[0]->kind == NodeKind::Name)
        if (auto it = lambdas.find(n.kids[0]->text); it != lambdas.end())
          argumentsAt(n, it->second, out);
      continue;
    }
    if (n.kind == NodeKind::LetIn && n.kids.size() > 3) {
      // A desugared ref binder that writes back rebinds its source.
      if (auto r = refLets_.find(&n);
          r != refLets_.end() && r->second.mode == "inout")
        out.insert(r->second.source->name);
      const Node &v = *n.kids[3];
      if (v.kind == NodeKind::Lambda)
        lambdas[n.text] = threadedByLambda(v);
      if (v.kind == NodeKind::Index && !v.kids.empty() &&
          v.kids[0]->kind == NodeKind::Name)
        inner[n.text] = v.kids[0]->text;
      else if (auto mk = entryCall(v); mk && mk->first->kind == NodeKind::Name)
        inner[n.text] = mk->first->text;
      continue;
    }
    // An `inout` binder in a pattern, `let { inout a; _ } = p` or
    // `Some (inout x)`, writes back into the value it takes apart, so
    // it rebinds that value's root (ADR 0112, section 2).
    if (n.kind == NodeKind::Match && n.kids.size() > 1 &&
        llvm::any_of(llvm::drop_begin(n.kids), [](const syntax::NodePtr &a) {
          return !a->kids.empty() && firstNode(*a->kids[0], [](const Node &k) {
                                       return k.kind == NodeKind::PVar &&
                                              k.flags == "inout";
                                     }) != nullptr;
        })) {
      const Node *r = n.kids[0].get();
      while (r->kind == NodeKind::Field && !r->kids.empty())
        r = r->kids[0].get();
      if (r->kind == NodeKind::Name && r->flags.empty())
        out.insert(r->text);
    }
    // `let e, inserted = insert m k v ? in`: e is element 0's binder.
    if (n.kind == NodeKind::Match && n.flags == "let" && n.kids.size() > 1 &&
        !n.kids[1]->kids.empty())
      if (auto mk = entryCall(*n.kids[0]);
          mk && mk->first->kind == NodeKind::Name) {
        const Node &pat = *n.kids[1]->kids[0];
        if (pat.kind == NodeKind::PRecord && pat.flags == "tuple" &&
            !pat.kids.empty() && !pat.kids[0]->kids.empty()) {
          const Node &e = *pat.kids[0]->kids[0];
          const Node &core =
              e.kind == NodeKind::PTyped && !e.kids.empty() ? *e.kids[0] : e;
          if (core.kind == NodeKind::PVar)
            inner[core.text] = mk->first->text;
        }
      }
    if (n.kind != NodeKind::Assign || n.kids.empty())
      continue;
    const Node &place = *n.kids[0];
    // `p.r <- v` rebinds the record `p`, and `m.[k] <- v` the container.
    if ((place.kind == NodeKind::Field || place.kind == NodeKind::Index) &&
        !place.kids.empty() && place.kids[0]->kind == NodeKind::Name)
      out.insert(place.kids[0]->text);
    if (place.kind != NodeKind::Name)
      continue;
    out.insert(place.text);
    if (auto it = inner.find(place.text); it != inner.end())
      out.insert(it->second);
    else
      pending.refMaps.insert(place.text);
  }
}

// The variables that call `n` rebinds: those passed to a threaded
// parameter, and a closure that writes a capture with what it writes.
void Gen::collectCall(const Node &n,
                      std::map<std::string, std::vector<size_t>> &byCallee,
                      std::set<std::string> &out, Pending &pending) {
  // `f<u8> x` threads the same arguments as `f x` (#922).
  const Node *fn = n.kids[0].get();
  if (fn->kind == NodeKind::Instantiate && !fn->kids.empty())
    fn = fn->kids[0].get();
  // `move m.[lo .. hi] d` and `splice m.[lo .. hi] d`, as `~>` writes
  // them, rebind both maps; genApply resolves the callee only once it
  // has taken the range apart, so the call's arguments say it here.
  if (fn->kind == NodeKind::Name && isRangeMove(fn->text) &&
      n.kids.size() == 3 && n.kids[1]->kind == NodeKind::Index &&
      n.kids[1]->kids.size() == 2 &&
      n.kids[1]->kids[1]->kind == NodeKind::Range) {
    if (n.kids[1]->kids[0]->kind == NodeKind::Name)
      out.insert(n.kids[1]->kids[0]->text);
    if (n.kids[2]->kind == NodeKind::Name)
      out.insert(n.kids[2]->text);
  }
  if (fn->kind == NodeKind::Name) {
    // A call that falls back to the module of its first argument's type
    // threads what that module's function does.
    std::string callee = fn->text;
    if (fn == n.kids[0].get())
      if (std::string q = containerCallee(n); !q.empty())
        callee = q;
    if (fn == n.kids[0].get() && !overloadSet(fn->text).empty())
      if (std::string q = requirementCallee(n); !q.empty())
        callee = q;
    auto it = byCallee.find(callee);
    if (it == byCallee.end())
      it = byCallee.emplace(callee, threadedArgs(callee)).first;
    argumentsAt(n, it->second, out);
    // A closure in scope: its type says which `apply` it is.
    pending.calls[fn->text].push_back(&n);
  }
  // A closure that writes a capture is threaded through each use, and so
  // is what it writes (ADR 0044, section 6).
  for (const syntax::NodePtr &k : n.kids) {
    if (k->kind == NodeKind::Name && k->flags.empty())
      pending.closures.insert(k->text);
    if (k->kind == NodeKind::Lambda)
      for (const syntax::NodePtr &c : k->kids)
        if (c->kind == NodeKind::Captures)
          for (const syntax::NodePtr &cap : c->kids)
            if (cap->flags == "inout")
              out.insert(cap->text);
  }
}

// The positions of the arguments that a call of `name` threads: its
// `inout` and `out` parameters, over every overload.
std::vector<size_t> Gen::threadedArgs(const std::string &name) {
  // A function that takes a function is kept apart from the overloads,
  // and instantiated for each function passed, but threads its `inout`
  // arguments all the same.
  std::vector<sema::FuncSig *> callees = overloadSet(name);
  if (auto h = findHof(name); h != hofs_.end())
    for (sema::FuncSig &sig : h->second)
      callees.push_back(&sig);
  std::vector<size_t> through;
  for (sema::FuncSig *sig : callees) {
    if ((sig->isGeneric() || !sig->fnParams.empty()) && sig->item) {
      // A generic's parameters are resolved per instance, so read the
      // modifiers from its syntax. Type parameters are deduced, so a
      // call passes no argument for them; `carried` drops buffers by
      // the caller's types.
      size_t arg = 0;
      for (const syntax::NodePtr &p : sig->item->kids[0]->kids) {
        if (p->kind != NodeKind::Param)
          continue;
        if (llvm::is_contained(sig->typeParams, p->text))
          continue;
        const Node *annot = p->kids.empty() ? nullptr : p->kids[0].get();
        const Node *mods =
            annot && !annot->kids.empty() ? annot->kids[0].get() : nullptr;
        if (mods && (sema::hasModifier(mods->text, "inout") ||
                     sema::hasModifier(mods->text, "out")))
          through.push_back(arg);
        ++arg;
      }
    } else {
      std::vector<size_t> t = threaded(*sig);
      through.insert(through.end(), t.begin(), t.end());
    }
  }
  return through;
}

llvm::SmallVector<Value> Gen::values(const std::vector<BindingPtr> &bs) {
  llvm::SmallVector<Value> out;
  for (const BindingPtr &b : bs)
    out.push_back(b->value);
  return out;
}

void Gen::setValues(const std::vector<BindingPtr> &bs, mlir::ValueRange vs) {
  for (size_t i = 0; i < bs.size(); ++i) {
    bs[i]->value = vs[i];
    // MLIR gives a loop's argument the place of its first value, whose
    // name is another local's in `let m : mutable t = n`.
    if (auto a = mlir::dyn_cast<mlir::BlockArgument>(vs[i]);
        a && options_.debugNames &&
        !mlir::isa_and_nonnull<mlir::func::FuncOp>(a.getOwner()->getParentOp()))
      if (auto at = a.getLoc()->findInstanceOf<mlir::FileLineColLoc>())
        a.setLoc(at);
    debugName(vs[i], bs[i]->name, bs[i]->type);
  }
}

// Puts back what locals held before a branch, to make what runs when the
// branch is not taken. The program assigns nothing here, so the debugger
// is told nothing.
void Gen::restoreValues(const std::vector<BindingPtr> &bs,
                        mlir::ValueRange vs) {
  for (size_t i = 0; i < bs.size(); ++i)
    bs[i]->value = vs[i];
}

// `piac -g` (#658): marks the value of local `name` for the debugger.
// The location of the op that computes it, or of the block argument that
// carries it into a loop, becomes `NameLoc(name, FusedLoc<{type, name}>
// ([where]))`: the local's name, then its Pia type and the type's text as
// the fused location's metadata, and for a type holding variants, each
// variant's constructors in tag order as `cases`. Lowering keeps
// locations, so codegen finds the name and the type on the LLVM op that
// computes the value (src/codegen/DebugInfo.cpp). Contracts and spec
// values are erased.
//
// A record built here names each field's value as `q.x`, with the whole
// record's type, since ScalarizeRecords keeps the fields and drops the
// record; it names a record parameter's arguments the same way. An op
// may hold several locals, and gets each name; a block argument keeps its
// first, which the verifier and ScalarizeRecords read.
//
// `where` is the assignment or `let` that gives the local `v`, and `init`
// a `let`'s value.
void Gen::debugName(Value v, llvm::StringRef name, Type t, const Node *where,
                    const Node *init) {
  if (!options_.debugNames || contract_ || ghost_ || !v || !t)
    return;
  std::string shown = debugShown(name);
  if (shown.empty())
    return;
  // A constant is no op once lowered, so it is computed nowhere.
  bool here = computedHere(v) && !v.getDefiningOp<ConstantOp>();
  mlir::DictionaryAttr about = debugMeta(t);
  if (options_.debugPlaces && !here)
    debugPlace(v, shown, about, where ? loc(*where) : lineOf(v.getLoc()));
  else if (options_.debugSets && where && !here)
    debugSet(v, shown, about, t, init ? *init : *where, /*kills=*/!init);
  else
    debugPiece(v, shown, about, t);
}

// The name a debugger shows local `name` by, or "" for one that only
// piac knows of. The generator that `for y in g` walks is a copy of `g`
// in a hidden local, shown as `y$gen`, or `walk$gen` for a pattern, which no
// Pia name can be and both gdb and lldb can read.
std::string Gen::debugShown(llvm::StringRef name) const {
  if (auto it = debugWalks_.find(name.str()); it != debugWalks_.end())
    return it->second;
  if (name.empty() || name.starts_with("__") || name == kYieldedLength ||
      name == "yielded" || name.find_first_of("#$ ") != llvm::StringRef::npos)
    return "";
  return name.str();
}

// What the debugger is told of a local of type `t`.
mlir::DictionaryAttr Gen::debugMeta(Type t) {
  llvm::SmallVector<mlir::NamedAttribute> meta{
      b_.getNamedAttr("type", mlir::TypeAttr::get(t)),
      b_.getNamedAttr("name", b_.getStringAttr(sema::typeName(t)))};
  llvm::SmallVector<mlir::NamedAttribute> cases;
  debugCases(t, cases);
  if (!cases.empty())
    meta.push_back(b_.getNamedAttr("cases", b_.getDictionaryAttr(cases)));
  // A record whose `@lower` is a `vector<...>`, such as `simd f32 4`, is
  // one vector value once lowered, not its fields (ADR 0087).
  if (const sema::TypeResolver::TypeLowering *tl = typeLowering(t);
      tl && tl->vector)
    meta.push_back(b_.getNamedAttr("vector", b_.getStringAttr(tl->field)));
  return b_.getDictionaryAttr(meta);
}

// At a `yield` or a `wait` (#77): the value each local in scope holds. A
// value's own name does not say, since `let old = n in n <- n + 1` leaves it
// both.
void Gen::debugYield(const Node &n) {
  if (!options_.debugNames || contract_ || ghost_)
    return;
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope) {
      if (!x || x->isParam || x->spec || !x->value || !x->type ||
          moved_.count(x))
        continue;
      std::string shown = debugShown(name);
      if (shown.empty())
        continue;
      auto held = create<DebugLocalOp>(
          mlir::NameLoc::get(
              b_.getStringAttr(shown),
              mlir::FusedLoc::get(&ctx_, {loc(n)}, debugMeta(x->type))),
          mlir::ValueRange{x->value});
      held->setAttr("pia.at_yield", b_.getUnitAttr());
    }
}

// Optimised, an op of its own would change what MLIR's passes do, so what
// an assignment gives a local is told beside the code (#1858). The
// function's location carries a list of `{name, meta, from, to, pieces}`:
// the local is given its value after the source position `from`, in the
// region of the program that ends at `to`. Each piece says what the local
// or its field holds: a constant, the value of another local that is a
// parameter or a loop's (`holder`), or the value of the op whose location
// names the local with this entry's number as `set`. Codegen finds the
// place in what the passes left. A `kills` entry that finds no value there
// says the local has none to show, so it is never shown an old one.
void Gen::debugSet(Value v, llvm::StringRef name, mlir::DictionaryAttr meta,
                   Type t, const Node &where, bool kills) {
  llvm::SmallVector<mlir::NamedAttribute> own(meta.begin(), meta.end());
  own.push_back(
      b_.getNamedAttr("set", b_.getI64IntegerAttr(debugSets_.size())));
  llvm::SmallVector<mlir::Attribute> pieces;
  if (v)
    debugSetPiece(v, name.str(), b_.getDictionaryAttr(own), t, pieces);
  llvm::SmallVector<mlir::NamedAttribute> entry{
      b_.getNamedAttr("name", b_.getStringAttr(name)),
      b_.getNamedAttr("meta", meta),
      b_.getNamedAttr("from", mlir::LocationAttr(lastLoc(where))),
      b_.getNamedAttr("pieces", b_.getArrayAttr(pieces))};
  if (debugRegion_)
    entry.push_back(
        b_.getNamedAttr("to", mlir::LocationAttr(lastLoc(*debugRegion_))));
  if (kills)
    entry.push_back(b_.getNamedAttr("kills", b_.getUnitAttr()));
  debugSets_.push_back(b_.getDictionaryAttr(entry));
}

void Gen::debugSetPiece(Value v, const std::string &name,
                        mlir::DictionaryAttr meta, Type t,
                        llvm::SmallVectorImpl<mlir::Attribute> &pieces) {
  auto add = [&](llvm::StringRef what, mlir::Attribute a) {
    pieces.push_back(
        b_.getDictionaryAttr({b_.getNamedAttr("name", b_.getStringAttr(name)),
                              b_.getNamedAttr(what, a)}));
  };
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
    if (auto held = arg.getLoc()->findInstanceOf<mlir::NameLoc>())
      add("holder", held.getName());
    return;
  }
  mlir::Operation *op = v.getDefiningOp();
  if (auto k = mlir::dyn_cast<ConstantOp>(op)) {
    add("value", k.getValueAttr());
    return;
  }
  auto record = mlir::dyn_cast<RecordOp>(op);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (record && rt) {
    for (auto [i, field] : llvm::enumerate(record.getFields()))
      if (!rt.isSpecField(i))
        debugSetPiece(field, cat(name, ".", rt.getFieldNames()[i].str()), meta,
                      rt.getFieldTypes()[i], pieces);
    return;
  }
  debugPiece(v, name, meta, t);
}

// What the locals `bs` hold after `n`, which gave them values on some of
// its paths. One value that is all an `if` makes keeps its name through
// lowering; of several, none can be told from the rest.
void Gen::debugMerged(const std::vector<BindingPtr> &bs, mlir::scf::IfOp ifOp,
                      const Node &n) {
  if (!options_.debugSets || contract_ || ghost_)
    return;
  for (const BindingPtr &b : bs) {
    if (ifOp.getNumResults() == 1)
      debugMerge_ = ifOp;
    debugName(b->value, b->name, b->type, &n);
    debugMerge_ = nullptr;
  }
}

// The last position in `n`, where all it does has been written.
Location Gen::lastLoc(const Node &n) {
  syntax::SourceLoc last = n.loc;
  syntax::preorder(n, [&](const Node &k) {
    if (k.loc.origin == last.origin &&
        std::pair(k.loc.line, k.loc.column) > std::pair(last.line, last.column))
      last = k.loc;
    return true;
  });
  return loc(last);
}

// The line of `at`, without the names of the locals it holds.
Location Gen::lineOf(Location at) {
  if (auto line = at->findInstanceOf<mlir::FileLineColLoc>())
    return line;
  return at;
}

// Whether the op just made computes `v` and names no local yet, so that
// naming it says both what a local holds and from where on.
bool Gen::computedHere(Value v) {
  mlir::Block *block = b_.getInsertionBlock();
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v))
    return arg.getOwner() == block && block->empty() &&
           !arg.getLoc()->findInstanceOf<mlir::NameLoc>();
  mlir::Operation *op = v.getDefiningOp();
  return op->getBlock() == block &&
         std::next(op->getIterator()) == b_.getInsertionPoint() &&
         op->getNumResults() == 1 && op->getNumRegions() == 0 &&
         !mlir::isa<RecordOp>(op) &&
         !op->getLoc()->findInstanceOf<mlir::NameLoc>();
}

// Tells the debugger that local `name` holds `v` from here on, where `v`
// was computed before: `m <- b` leaves `m` what it was until it runs, and
// the branch that holds it may not run at all (#1853).
void Gen::debugPlace(Value v, llvm::StringRef name, mlir::DictionaryAttr meta,
                     Location at) {
  create<DebugLocalOp>(
      mlir::NameLoc::get(b_.getStringAttr(name),
                         mlir::FusedLoc::get(&ctx_, {at}, meta)),
      mlir::ValueRange{v});
}

// A loop index used only to index buffers is the induction variable
// itself once `from_index` folds away, which drops the name debugName
// put on it; the induction variable carries the name too. Codegen
// describes it only where its type is the index's lowered width.
void Gen::debugIndex(mlir::BlockArgument iv, Value named) {
  if (options_.debugNames && named.getDefiningOp())
    iv.setLoc(named.getDefiningOp()->getLoc());
}

// Each variant `t` holds, by name, with its constructors in tag order.
void Gen::debugCases(Type t, llvm::SmallVectorImpl<mlir::NamedAttribute> &out) {
  if (auto a = mlir::dyn_cast<ArrayType>(t)) {
    debugCases(a.getElementType(), out);
    return;
  }
  if (auto s = mlir::dyn_cast<SliceType>(t)) {
    debugCases(s.getElementType(), out);
    return;
  }
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return;
  std::string name = sema::typeName(rt);
  if (types_.isVariant(rt) &&
      llvm::none_of(out, [&](auto &n) { return n.getName() == name; })) {
    std::vector<const sema::Ctor *> ctors = types_.ctorsOf(rt);
    llvm::SmallVector<mlir::Attribute> names(ctors.size(),
                                             b_.getStringAttr(""));
    for (const sema::Ctor *c : ctors)
      if (c->tag < names.size())
        names[c->tag] = b_.getStringAttr(c->name);
    out.push_back(b_.getNamedAttr(name, b_.getArrayAttr(names)));
  }
  for (Type f : rt.getFieldTypes())
    debugCases(f, out);
}

void Gen::debugPiece(Value v, const std::string &name,
                     mlir::DictionaryAttr meta, Type t) {
  auto named = [&](Location at) {
    return mlir::NameLoc::get(b_.getStringAttr(name),
                              mlir::FusedLoc::get(&ctx_, {at}, meta));
  };
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
    if (!arg.getLoc()->findInstanceOf<mlir::NameLoc>())
      arg.setLoc(named(arg.getLoc()));
    return;
  }
  mlir::Operation *op = v.getDefiningOp();
  if (!op)
    return;
  if (auto record = mlir::dyn_cast<RecordOp>(op); record && rt) {
    for (auto [i, field] : llvm::enumerate(record.getFields()))
      if (!rt.isSpecField(i))
        debugPiece(field, cat(name, ".", rt.getFieldNames()[i].str()), meta,
                   rt.getFieldTypes()[i]);
    return;
  }
  // A loop's or a branch's result has no one op that computes it once
  // lowered, so it stays unnamed, but for one `debugMerged` names.
  if (op->getNumResults() != 1 ||
      (op->getNumRegions() != 0 && op != debugMerge_))
    return;
  Location at = op->getLoc();
  bool isNamed = false, has = false;
  at->walk([&](mlir::Location l) {
    if (auto n = mlir::dyn_cast<mlir::NameLoc>(l)) {
      isNamed = true;
      auto f = mlir::dyn_cast<mlir::FusedLoc>(n.getChildLoc());
      has |= n.getName().getValue() == name && f && f.getMetadata() == meta;
    }
    return mlir::WalkResult::advance();
  });
  if (has)
    return;
  if (!isNamed) {
    op->setLoc(named(at));
    return;
  }
  // Translation merges a fused location's parts into one line, so the
  // next name wraps the op's own line, which it already has.
  Location line = at;
  if (auto f = at->findInstanceOf<mlir::FileLineColLoc>())
    line = f;
  op->setLoc(mlir::FusedLoc::get(&ctx_, {at, named(line)}));
}

// `let crc_table : [u32; 256] = [...]`: a top-level array of literals is
// constant data, not a function. Each use reads it from read-only data.
// One an interface lists is a function too, for the code of importers,
// which knows only its type: an instance of a generic that reads it calls
// the function (#1808).
void Gen::collectConstants(const Node &program) {
  std::set<std::string> listed;
  for (const syntax::NodePtr &header : program.kids)
    if (header->kind == NodeKind::ModuleHeader)
      for (const syntax::NodePtr &item : program.kids)
        if (item->kind == NodeKind::Interface &&
            llvm::any_of(header->kids[1]->kids, [&](const NodePtr &path) {
              return path->text == item->text;
            }))
          for (const syntax::NodePtr &k : item->kids)
            if (k->kind == NodeKind::SigVal)
              listed.insert(k->text);
  // `let greeting = "Hello"`: a slice of constant bytes. One may be made of
  // others, `greeting ++ "!"`, which the names' order puts before or after it.
  auto constantText =
      [&](const sema::FuncSig &sig) -> std::optional<std::string> {
    auto slice = mlir::dyn_cast_or_null<SliceType>(sig.result);
    // A REPL cell's value is asked for by calling it.
    if (sig.name.starts_with("__pia_eval_") || !sig.params.empty() ||
        sig.isGeneric() || !sig.item->kids[2]->kids.empty() ||
        (sig.result && !(slice && isByte(slice.getElementType()))))
      return std::nullopt;
    return literalText(*sig.item->kids[3]);
  };
  for (bool more = true; more;) {
    more = false;
    for (const auto &[name, sig] : sigs_)
      if (!texts_.contains(sig.name))
        if (std::optional<std::string> text = constantText(sig)) {
          texts_[sig.name] = {*text, sig.result && !sig.literalResult};
          more = true;
        }
  }
  for (auto it = sigs_.begin(); it != sigs_.end();) {
    const sema::FuncSig &sig = it->second;
    auto arr = mlir::dyn_cast_or_null<ArrayType>(sig.result);
    const Node &body = *sig.item->kids[3];
    if (sig.name.starts_with("__pia_eval_")) {
      ++it;
      continue;
    }
    bool text = texts_.contains(sig.name);
    if (sig.literalResult && !sig.isGeneric() && !text) {
      needLiteral(body, cat("'", sig.name, "' is a string literal"));
      ++it;
      continue;
    }
    if (text) {
      if (listed.contains(sig.name))
        ++it;
      else
        it = sigs_.erase(it);
      continue;
    }
    // One with contracts stays a function, so they are proved.
    if (!sig.params.empty() || !arr || !sig.item->kids[2]->kids.empty()) {
      ++it;
      continue;
    }
    // Text that is joined, cut or named is bytes as one literal is (#2619).
    std::optional<std::string> bytes;
    if (body.kind != NodeKind::ListLit && body.kind != NodeKind::StringLit) {
      if (isByte(arr.getElementType()))
        bytes = literalText(body);
      if (!bytes) {
        ++it;
        continue;
      }
    }
    if (auto values =
            bytes ? textValues(body, *bytes, arr) : constValues(body, arr))
      consts_[sig.name] = {arr, *values};
    if (listed.count(sig.name))
      ++it;
    else
      it = sigs_.erase(it);
  }
}

// `let blob : [u8] @embed(file = "...")` (ADR 0070): resolved hermetically
// from --embed / --embed-path and lowered to `pia.embed` + direct LLVM
// ConstantDataArray emission.
void Gen::collectEmbeds(const Node &program) {
  const Node *header = nullptr;
  for (const syntax::NodePtr &item : program.kids)
    if (item->kind == NodeKind::ModuleHeader)
      header = item.get();
  std::string modulePrefix;
  std::set<std::string> exportedEmbeds;
  if (header) {
    modulePrefix = header->text;
    std::replace(modulePrefix.begin(), modulePrefix.end(), '.', '$');
    modulePrefix += "$";
    std::set<std::string> claimed;
    for (const syntax::NodePtr &path : header->kids[1]->kids)
      claimed.insert(path->text);
    for (const syntax::NodePtr &item : program.kids)
      if (item->kind == NodeKind::Interface && claimed.count(item->text))
        for (const syntax::NodePtr &k : item->kids)
          if (k->kind == NodeKind::SigVal && syntax::findSigEmbedAttr(*k))
            exportedEmbeds.insert(k->text);
  }
  std::map<std::string, std::string> usedSymbols;
  for (auto it = sigs_.begin(); it != sigs_.end();) {
    const sema::FuncSig &sig = it->second;
    const Node *attr = syntax::findEmbedAttr(*sig.item);
    if (!attr) {
      ++it;
      continue;
    }
    auto slice = mlir::dyn_cast_or_null<SliceType>(sig.result);
    if (!slice) {
      it = sigs_.erase(it);
      continue;
    }
    // An imported `@embed` from another module's `.piai` (ADR 0070 step 3):
    // its bytes live in the exporting module's object file, so we only record
    // its exact length and link symbol here.
    if (sig.item->flags.rfind("import", 0) == 0) {
      auto meta = syntax::parseInterfaceEmbedAttr(*attr, diags_);
      if (meta) {
        std::string sym = meta->symbol;
        if (sym.empty()) {
          std::string mangled = sig.name;
          std::replace(mangled.begin(), mangled.end(), '.', '$');
          sym = cat("pia$", mangled);
        }
        embeds_[sig.name] = {slice, std::move(sym),
                             static_cast<int64_t>(meta->length)};
      }
      it = sigs_.erase(it);
      continue;
    }
    auto spec = syntax::parseEmbedAttr(*attr, diags_);
    if (!spec) {
      it = sigs_.erase(it);
      continue;
    }
    auto bytes = syntax::resolveEmbedFile(spec->file, options_.embeds,
                                          attr->loc, diags_);
    if (!bytes) {
      it = sigs_.erase(it);
      continue;
    }
    bool isExported = exportedEmbeds.count(sig.name) != 0;
    std::string sym = spec->hasExplicitSymbol ? spec->symbol
                      : isExported
                          ? (cat("pia$", modulePrefix, sig.name))
                          : (cat("__pia_embed_", modulePrefix, sig.name));
    auto [seenIt, fresh] = usedSymbols.emplace(sym, sig.name);
    if (!fresh) {
      diags_.error(attr->loc,
                   cat("duplicate embedded symbol '", sym,
                       "' (already used by '", seenIt->second, "')"));
      it = sigs_.erase(it);
      continue;
    }
    int64_t len = static_cast<int64_t>(bytes->size());
    embeds_[sig.name] = {slice, sym, len};
    if (options_.resolvedEmbeds) {
      syntax::EmbeddedBlob blob;
      blob.name = sig.name;
      blob.file = std::move(spec->file);
      blob.symbol = std::move(sym);
      blob.section = std::move(spec->section);
      blob.align = spec->align;
      blob.isExternal = spec->hasExplicitSymbol || isExported;
      blob.emitLenSymbol = spec->hasExplicitSymbol;
      blob.bytes = std::move(*bytes);
      options_.resolvedEmbeds->push_back(std::move(blob));
    }
    it = sigs_.erase(it);
  }
}

// `v` with every array it holds, in fields of records at any depth,
// copied into storage of its own.
Value Gen::ownArrays(Location l, Value v) {
  if (auto at = mlir::dyn_cast<ArrayType>(v.getType())) {
    Value storage = create<RegionOp>(l, at);
    create<CopyOp>(l, v, storage);
    return storage;
  }
  auto rt = mlir::dyn_cast<RecordType>(v.getType());
  if (!rt || types_.isVariant(rt) || !holdsArray(rt))
    return v;
  llvm::SmallVector<Value> fields;
  for (auto [name, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes()))
    fields.push_back(ownArrays(l, create<FieldOp>(l, ft, v, name)));
  return create<RecordOp>(l, rt, fields);
}

// Whether an expression makes the arrays its value holds: a call, whose
// result has storage of its own, an array literal, or `zeros`. Any other
// may read them from a local, a parameter or a buffer.
bool Gen::makesArrays(const Node &n) {
  return n.kind == NodeKind::Apply || n.kind == NodeKind::ListLit || isZeros(n);
}

// Whether a record holds an array, in a field at any depth.
bool Gen::holdsArray(Type t) {
  if (mlir::isa<ArrayType>(t))
    return true;
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || types_.isVariant(rt))
    return false;
  for (Type ft : rt.getFieldTypes())
    if (holdsArray(ft))
      return true;
  return false;
}

// The same, in a variant's payload as well.
bool Gen::holdsArrays(Type t, unsigned depth) {
  if (mlir::isa<ArrayType>(t))
    return true;
  auto rt = mlir::dyn_cast<RecordType>(t);
  return rt && depth <= 8 && llvm::any_of(rt.getFieldTypes(), [&](Type f) {
           return holdsArrays(f, depth + 1);
         });
}

// Whether every element of an array literal is an integer literal, so
// it can be constant data.
bool Gen::constantElements(const Node &lit) {
  for (const syntax::NodePtr &k : lit.kids) {
    const Node *e = k.get();
    if (e->kind == NodeKind::Neg && e->kids.size() == 1)
      e = e->kids[0].get();
    if (e->kind != NodeKind::IntLit)
      return false;
  }
  return true;
}

// Fresh storage for a local array (`pia.region`), with the literal's
// elements stored into it one by one, or another array copied in.
R Gen::genLocalArray(const Node &value, ArrayType arr) {
  Location l = loc(value);
  bool owners = !contract_ && !ghost_ && ownerArray(arr);
  if (owners && (!letStorage_ || ownerArray(arr.getElementType()) ||
                 (value.kind != NodeKind::ListLit && !isZeros(value))))
    return fail(value, ownerArrayMessage(arr));
  letStorage_ = false;
  Value storage = create<RegionOp>(l, arr);
  // A region's elements start as zero.
  Type elem = arr.getElementType();
  if (isZeros(value)) {
    if (arr.getLength() > 0 && ((!contract_ && !ghost_) || specArray_)) {
      if (holdsRefined(elem)) {
        Value first = create<LoadOp>(
            l, elem, storage, create<mlir::arith::ConstantIndexOp>(l, 0));
        if (!keepsType(l, first, elem, "zero", Keep::made))
          return std::nullopt;
      }
      if (!keepsZeros(l, elem))
        return std::nullopt;
      keepsZeroCalls(l, elem);
    }
    return TV{storage, arr};
  }
  if (value.kind == NodeKind::ListLit) {
    if (value.kids.size() != arr.getLength())
      return fail(value, cat("an array literal for ", typeName(arr), " needs ",
                             plural(arr.getLength(), "element"), ", found ",
                             value.kids.size()));
    Operands made(*this);
    BindingPtr array = viewsStorage(elem) && !contract_ && !ghost_
                           ? made.array(TV{storage, arr})
                           : nullptr;
    for (size_t i = 0; i < value.kids.size(); ++i) {
      const Node &k = *value.kids[i];
      R e = genExpr(k, elem);
      if (!e)
        return e;
      R c = coerce(*e, elem, k);
      if (!c)
        return c;
      if (!keepsType(loc(k), c->value, elem, "the element") ||
          (specArray_ && !keepsRecs(loc(k), c->value, elem, "the element",
                                    Keep::slot, /*spec=*/true)))
        return std::nullopt;
      Value at =
          create<mlir::arith::ConstantIndexOp>(loc(k), static_cast<int64_t>(i));
      auto store = create<StoreOp>(loc(k), c->value, storage, at);
      if (!launchItem_)
        fillElement(store, elem);
      if (array)
        viewsOf(array, k);
    }
    noteLenders(value, TV{storage, arr});
    return TV{storage, arr};
  }
  R src = genExpr(value, arr);
  if (!src)
    return src;
  R c = coerce(*src, arr, value);
  if (!c)
    return c;
  create<CopyOp>(l, c->value, storage);
  return TV{storage, arr};
}

// `zeros`, an array of zero elements of the type it is bound at, unless
// the program defines the name itself (ADR 0058).
bool Gen::isZeros(const Node &n) {
  return n.kind == NodeKind::Name && n.flags.empty() && n.text == "zeros" &&
         !lookup("zeros") && overloadSet("zeros").empty();
}

// Whether `t` is `u8`, a string literal's element.
bool Gen::isByte(Type t) {
  auto i = mlir::dyn_cast<IntType>(t);
  return i && i.getLo() == 0 && i.getHi() == 255;
}

mlir::ArrayAttr Gen::byteValues(llvm::StringRef text) {
  llvm::SmallVector<mlir::Attribute> values;
  for (unsigned char c : text.bytes())
    values.push_back(b_.getIntegerAttr(b_.getIntegerType(kWidth), c));
  return b_.getArrayAttr(values);
}

// `"abc"`: constant data, an array where one is expected and otherwise a
// `[u8]` of all of it, whose length and bytes the verifier knows.
R Gen::genString(const Node &n, Type expected) {
  if (auto arr = mlir::dyn_cast_or_null<ArrayType>(expected)) {
    auto values = constValues(n, arr);
    if (!values)
      return std::nullopt;
    return TV{create<ConstArrayOp>(loc(n), arr, *values, mlir::StringAttr())
                  .getResult(),
              arr};
  }
  return textValue(n, syntax::stringValue(n.text));
}

// The bytes of `text`, the value of `at`, for an array of them.
std::optional<mlir::ArrayAttr>
Gen::textValues(const Node &at, const std::string &text, ArrayType arr) {
  if (text.size() != arr.getLength()) {
    fail(at, cat("this string literal is ", plural(text.size(), "byte"),
                 ", and ", typeName(arr), " holds ", arr.getLength()));
    return std::nullopt;
  }
  return byteValues(text);
}

// The values of an array literal of integer literals, checked against
// the array type.
std::optional<mlir::ArrayAttr> Gen::constValues(const Node &lit,
                                                ArrayType arr) {
  auto elem = mlir::dyn_cast<IntType>(arr.getElementType());
  if (!elem) {
    fail(lit, cat("constant arrays of ", typeName(arr.getElementType()),
                  " are not supported yet"));
    return std::nullopt;
  }
  if (lit.kind == NodeKind::StringLit) {
    if (!isByte(elem)) {
      fail(lit, cat("a string literal is bytes, 'u8', and ", typeName(arr),
                    " holds ", typeName(elem)));
      return std::nullopt;
    }
    return textValues(lit, syntax::stringValue(lit.text), arr);
  }
  if (lit.kids.size() != arr.getLength()) {
    fail(lit,
         cat("an array literal for ", typeName(arr), " needs ",
             plural(arr.getLength(), "element"), ", found ", lit.kids.size()));
    return std::nullopt;
  }
  llvm::SmallVector<mlir::Attribute> values;
  for (const syntax::NodePtr &k : lit.kids) {
    const Node *n = k.get();
    bool negative = false;
    if (n->kind == NodeKind::Neg && n->kids.size() == 1) {
      negative = true;
      n = n->kids[0].get();
    }
    if (n->kind != NodeKind::IntLit) {
      fail(*k, "an array literal with computed elements needs storage of "
               "its own: bind it to a local first, as in "
               "'let a : [u8; 2] = [x; y] in ...'");
      return std::nullopt;
    }
    auto v = sema::parseIntLiteral(n->text);
    if (!v) {
      fail(*k, "invalid integer literal");
      return std::nullopt;
    }
    llvm::APInt x = negative ? -v->value : v->value;
    if (!elem.contains(x)) {
      fail(*k, cat(llvm::toString(x, 10, true), " does not fit in ",
                   typeName(elem)));
      return std::nullopt;
    }
    values.push_back(b_.getIntegerAttr(b_.getIntegerType(kWidth), x));
  }
  return b_.getArrayAttr(values);
}

// Whether `sig` is the equality @derive(eq) wrote for a record of
// integers and bools: its contract is then exactly that every field is
// equal, which is the solver's equality of the record, so an instance of
// a generic that compares values of a type parameter calls it where the
// generic proof has `=` (ADR 0043; Pia.Exec's monoids, ADR 0106).
// Floats are left out, since IEEE `=` is not identity.
bool Gen::isStructuralEq(const sema::FuncSig &sig) const {
  if (sig.params.size() != 2 || sig.params[0].type != sig.params[1].type ||
      !sig.item)
    return false;
  auto r = mlir::dyn_cast<RecordType>(sig.params[0].type);
  if (!r || sig.source() != "eq_" + r.getName().str())
    return false;
  std::string doc = cat("Field-by-field equality for ", r.getName().str(),
                        ", made by @derive(eq).");
  bool derived = llvm::any_of(sig.item->comments, [&](const NodePtr &c) {
    return c->text.find(doc) != std::string::npos;
  });
  return derived && llvm::all_of(r.getFieldTypes(), [](Type f) {
           return mlir::isa<IntType>(f) || f.isInteger(1);
         });
}

// An entry wrapper of module state (ADR 0120): each state it names is
// its global, bound under the state's name as the one-element buffer the
// function it calls takes. Between calls into the module every state
// meets its invariant, since its initial value was proved to and every
// function of the module keeps it, and only they write it, so the
// wrapper assumes it.
bool Gen::bindStates(const Node &item) {
  // A wrapper that holds the locks of `@locked` states takes them in the order
  // the module defines them, and binds each once it has its lock.
  for (const std::string &name : sema::statesLocked(item))
    if (!bindState(item, *options_.moduleState->states.at(name), false))
      return false;
  llvm::StringRef flags(item.flags);
  size_t at = flags.find("state_entry:");
  if (at == llvm::StringRef::npos)
    return true;
  const sema::ModuleState *ms = options_.moduleState;
  if (!ms) {
    fail(item, "module state needs piac's state pass");
    return false;
  }
  llvm::StringRef list = flags.substr(at + 12).split(' ').first;
  llvm::SmallVector<llvm::StringRef> names;
  list.split(names, ',', -1, false);
  // `main`'s wrapper stores the states whose values are computed at run
  // time before it reads them (ADR 0033): they meet their invariants by
  // proof, so it assumes nothing of them.
  llvm::SmallVector<llvm::StringRef> fresh;
  size_t fat = flags.find("state_fresh:");
  if (fat != llvm::StringRef::npos)
    flags.substr(fat + 12).split(' ').first.split(fresh, ',', -1, false);
  for (llvm::StringRef n : names) {
    auto d = ms->states.find(n.str());
    if (d == ms->states.end()) {
      fail(item, cat("unknown state '", n.str(), "'"));
      return false;
    }
    if (!bindState(item, *d->second, llvm::is_contained(fresh, n)))
      return false;
  }
  // An invariant over several states holds once all of them are bound. Where
  // one is stored first, the wrapper says so after its stores.
  for (llvm::StringRef n : names) {
    const sema::StateDecl &d = *ms->states.at(n.str());
    if (d.others.empty() || llvm::is_contained(fresh, n) ||
        llvm::any_of(d.others, [&](const std::string &o) {
          return llvm::is_contained(fresh, o) || !llvm::is_contained(names, o);
        }))
      continue;
    R p = genPredicate(*keep(syntax::clone(
        resolvedInvariant(cat("state ", d.name), *d.entryInvariant))));
    if (!p)
      return false;
    derivedAssume(loc(item), p->value);
  }
  return true;
}

// The invariant `written` of the state or static that `key` names.
const Node &Gen::resolvedInvariant(const std::string &key,
                                   const Node &written) const {
  auto r = stateInvariants_.find(key);
  return r == stateInvariants_.end() ? written : *r->second;
}

// Whether the state `name`, whose buffer is a `t`, has no bytes: its values
// are spec-only, or it is another module's, which holds them.
bool Gen::noBytes(const std::string &name, Type t) const {
  const auto &states = options_.moduleState->states;
  auto d = states.find(name);
  return (d != states.end() && d->second->foreign) ||
         !hasCodeLeaf(mlir::cast<ArrayType>(t).getElementType());
}

// Binds the state `decl` to its global, and assumes what holds of it
// between calls into the module, unless it is `fresh`.
bool Gen::bindState(const Node &item, const sema::StateDecl &decl, bool fresh) {
  std::string prefix = moduleName_;
  std::replace(prefix.begin(), prefix.end(), '.', '$');
  Type t = stateType(decl);
  if (!t)
    return false;
  llvm::SmallVector<int64_t> scalars(decl.init.begin(), decl.init.end());
  if (decl.initExpr &&
      !constantLeaves(*decl.initExpr, mlir::cast<ArrayType>(t).getElementType(),
                      scalars))
    return false;
  llvm::SmallVector<mlir::Attribute> init;
  for (int64_t v : scalars)
    init.push_back(b_.getI64IntegerAttr(v));
  std::string symbol =
      cat("__pia_state_", (prefix.empty() ? "" : cat(prefix, "$")), decl.name);
  if (decl.locked)
    if (auto why = whyStays(mlir::cast<ArrayType>(t).getElementType(),
                            &Crossing::sendable)) {
      fail(*decl.type,
           cat("'", decl.name,
               "' is @locked, so its value goes from one thread to another: ",
               *why));
      return false;
    }
  if (decl.locked)
    create<StateLockOp>(loc(item), b_.getStringAttr(symbol), mlir::UnitAttr());
  auto op = create<StateOp>(loc(item), t, b_.getStringAttr(symbol),
                            b_.getArrayAttr(init));
  if (decl.locked)
    op->setAttr("pia.locked", b_.getUnitAttr());
  if (decl.perThread)
    op->setAttr("pia.per_thread", b_.getStringAttr(decl.name));
  if (sidedState(decl.name))
    op->setAttr("pia.sided", b_.getUnitAttr());
  if (decl.entryInvariant)
    op->setAttr("pia.starts",
                b_.getStringAttr(cat(sema::kInitPrefix, decl.name)));
  BindingPtr b = bind(decl.name, op.getResult(), t, true);
  b->modifiers = "borrowed inout mutable";
  b->writable = true;
  b->entry = op.getResult();
  b->state = true;
  b->spec = noBytes(decl.name, t);
  if (b->spec)
    op->setAttr(PiaDialect::getSpecStateAttrName(), b_.getUnitAttr());
  b->lenders.push_back(regionBinding("program"));
  lendState(b);
  if (!assumeStateHeld(item, op.getResult(), t, !fresh))
    return false;
  if (decl.entryInvariant && decl.others.empty() && !fresh) {
    R p = genPredicate(*keep(syntax::clone(
        resolvedInvariant(cat("state ", decl.name), *decl.entryInvariant))));
    if (!p)
      return false;
    derivedAssume(loc(item), p->value);
  }
  return true;
}

// Whether the lambda being generated captures the state `name`.
bool Gen::capturedHere(const std::string &name) {
  BindingPtr self = lookup(kSelf);
  auto rt = self ? mlir::dyn_cast<RecordType>(self->type) : RecordType();
  return rt && rt.fieldIndex(name);
}

// The buffer `name` that a call at `n` passes for its callee: the one in
// scope, or, in a lambda that captures the state, its closure's.
const Node *Gen::staticArgument(const Node &n, const std::string &name) {
  auto arg = syntax::makeNode(NodeKind::Name, n.loc, name);
  if (!lookup(name) && capturedHere(name)) {
    auto field = syntax::makeNode(NodeKind::Field, n.loc, name);
    arg->text = kSelf;
    field->add(std::move(arg));
    arg = std::move(field);
  }
  return keep(std::move(arg));
}

// In the first run, a caller that no name says uses a state, such as one
// that drops a value at the end of its scope, does not hold the buffers a
// call of `sig` passes after `written` arguments: it reads their globals
// instead, and `close` gives it the buffers for the second run (#1792).
bool Gen::bindReached(const Node &n, const sema::FuncSig &sig, size_t written) {
  for (size_t i = written; i < sig.params.size(); ++i) {
    const std::string &name = sig.params[i].name;
    if (lookup(name) || capturedHere(name) || !staticFamily(name))
      continue;
    if (!bindState(n, *options_.moduleState->states.at(name), false))
      return false;
  }
  return true;
}

Type Gen::firstLeaf(Type t) {
  if (mlir::isa<mlir::NoneType>(t))
    return Type();
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return t;
  for (Type f : rt.getFieldTypes())
    if (Type leaf = firstLeaf(f))
      return leaf;
  return Type();
}

// The parameters of `sig` that are states, of the module's own or of a
// static's instance, whose element has a slot state: a function takes
// each with its value in its slot and gives it back so (#1254).
std::vector<size_t> Gen::heldStates(const sema::FuncSig &sig) {
  std::vector<size_t> out;
  const sema::ModuleState *ms = options_.moduleState;
  if (!ms)
    return out;
  for (size_t i = 0; i < sig.params.size(); ++i) {
    const sema::Param &p = sig.params[i];
    if (!p.isStatic && !ms->states.count(p.name))
      continue;
    auto arr = mlir::dyn_cast_or_null<ArrayType>(p.type);
    if (arr && stateHasSlot(arr.getElementType()))
      out.push_back(i);
  }
  return out;
}

// `moved s.[0] = false`: the state's value is in its slot.
Value Gen::stateHeld(const Node &at, Value buf) {
  std::optional<Value> zero =
      genIndexValue(*keep(syntax::makeNode(NodeKind::IntLit, at.loc, "0")));
  Value moved = create<MovedOp>(loc(at), b_.getI1Type(), buf, *zero);
  return create<mlir::arith::XOrIOp>(loc(at), moved, boolConst(loc(at), true));
}

// A state of a linear type, or one with a drop, holds its value between
// calls into the module: each function that takes it gives it back
// before it returns (sema::rewriteState says so in its contract). So an
// entry wrapper assumes its slot is full, or, for a state its launch
// stores at run time, empty until the store (#1254).
bool Gen::assumeStateHeld(const Node &at, Value buf, Type bufType, bool held) {
  auto arr = mlir::dyn_cast<ArrayType>(bufType);
  if (!arr || !stateHasSlot(arr.getElementType()))
    return true;
  Value h = stateHeld(at, buf);
  if (!held)
    h = create<mlir::arith::XOrIOp>(loc(at), h, boolConst(loc(at), true));
  derivedAssume(loc(at), h);
  return true;
}

std::string Gen::staticKey(const StaticInstance &i) {
  if (i.args.empty())
    return i.family; // a module state, which has one instance
  std::string k = cat(i.family, "<");
  for (size_t j = 0; j < i.args.size(); ++j)
    k += (j ? ", " : "") + typeName(i.args[j]);
  return cat(k, ">");
}

const sema::StaticFamily *Gen::staticFamily(const std::string &n) const {
  const sema::ModuleState *ms = options_.moduleState;
  if (!ms)
    return nullptr;
  auto f = ms->families.find(n);
  return f == ms->families.end() ? nullptr : &f->second;
}

bool Gen::perThread(const std::string &key) const {
  const sema::ModuleState *ms = options_.moduleState;
  if (!ms)
    return false;
  if (auto d = ms->states.find(key); d != ms->states.end())
    return d->second->perThread;
  const sema::StaticFamily *family = staticFamily(key.substr(0, key.find('<')));
  return family && family->perThread;
}

bool Gen::lockedState(const std::string &key) const {
  const sema::ModuleState *ms = options_.moduleState;
  if (!ms)
    return false;
  auto d = ms->states.find(key);
  return d != ms->states.end() && d->second->locked;
}

bool Gen::sidedState(const std::string &key) const {
  const sema::ModuleState *ms = options_.moduleState;
  if (!ms)
    return false;
  llvm::StringRef name(key);
  name.consume_back(syntax::kUsedSuffix);
  auto d = ms->states.find(name.str());
  return d != ms->states.end() && d->second->type &&
         d->second->type->flags == syntax::kSharedFlag;
}

bool Gen::hasStaticRef(const Node &n) {
  if (n.kind == NodeKind::Name && n.flags == sema::kStaticRefFlag)
    return true;
  for (const syntax::NodePtr &k : n.kids)
    if (hasStaticRef(*k))
      return true;
  return false;
}

// The code of a function reference is one too: its type says nothing of
// the instances its function reaches (#1841).
bool Gen::isStateEntry(const Node &item) {
  return item.flags.find("state_entry:") != std::string::npos ||
         hasFlag(item, "reference_entry") || stepsTask(item);
}

// Records what the applied types in `t` were made from, for typeNow.
void Gen::noteApplied(Type t) {
  if (!options_.collect || !t)
    return;
  while (true) {
    if (auto s = mlir::dyn_cast<SliceType>(t))
      t = s.getElementType();
    else if (auto a = mlir::dyn_cast<ArrayType>(t))
      t = a.getElementType();
    else
      break;
  }
  const sema::Instance *inst = types_.instanceOf(t);
  if (!inst || !options_.collect->applied
                    .try_emplace(t.getAsOpaquePointer(),
                                 Options::StaticFootprints::Applied{
                                     inst->generic, inst->args})
                    .second)
    return;
  for (Type a : inst->args)
    noteApplied(a);
}

// `t`, a type of the run that found the footprints, as this run has it. A
// type parameter's stand-in, a record with no fields, is the same in both.
Type Gen::typeNow(Type t) {
  if (!t || !options_.footprints)
    return t;
  if (auto s = mlir::dyn_cast<SliceType>(t))
    return SliceType::get(&ctx_, typeNow(s.getElementType()));
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return ArrayType::get(&ctx_, a.getLength(), typeNow(a.getElementType()));
  const auto &applied = options_.footprints->applied;
  if (auto it = applied.find(t.getAsOpaquePointer()); it != applied.end()) {
    llvm::SmallVector<Type> args;
    for (Type a : it->second.args)
      args.push_back(typeNow(a));
    Type now = types_.instantiate(it->second.generic, args, {});
    return now ? now : t;
  }
  if (auto r = mlir::dyn_cast<RecordType>(t); r && !r.getFieldTypes().empty())
    if (Type now = types_.named(r.getName().str()))
      return now;
  return t;
}

// Each static ref in `n` becomes the name of its instance's buffer, its
// type arguments resolved in the current type scopes.
bool Gen::nameInstances(syntax::NodePtr &n,
                        std::map<std::string, StaticInstance> &found) {
  if (n->kind == NodeKind::Quote)
    return true;
  if (n->kind == NodeKind::Name && n->flags == sema::kStaticRefFlag) {
    StaticInstance inst{n->text, {}};
    for (const syntax::NodePtr &a : n->kids) {
      syntax::NodePtr tn = typeNodeOf(*a);
      Type t = tn ? types_.resolve(*keep(std::move(tn))) : Type();
      if (!t) {
        fail(*a, cat("the static '", n->text,
                     "' takes types, and this is "
                     "not one"));
        return false;
      }
      noteApplied(t);
      inst.args.push_back(t);
    }
    std::string key = staticKey(inst);
    found.emplace(key, inst);
    n = syntax::makeNode(NodeKind::Name, n->loc, key);
    return true;
  }
  for (syntax::NodePtr &k : n->kids)
    if (!nameInstances(k, found))
      return false;
  return true;
}

// The instances `n` assigns, `key <- e` or a write to part of one.
void Gen::assignedInstances(const Node &n,
                            const std::map<std::string, StaticInstance> &in,
                            std::set<std::string> &out) {
  if (n.kind == NodeKind::Quote)
    return;
  if (n.kind == NodeKind::Assign && !n.kids.empty()) {
    const Node *target = n.kids[0].get();
    while (
        (target->kind == NodeKind::Field || target->kind == NodeKind::Index) &&
        !target->kids.empty())
      target = target->kids[0].get();
    if (target->kind == NodeKind::Name && in.count(target->text))
      out.insert(target->text);
  }
  // A lambda that captures one `inout` may write it when it is called.
  if (n.kind == NodeKind::Captures)
    for (const syntax::NodePtr &c : n.kids)
      if (c->flags == "inout" && in.count(c->text))
        out.insert(c->text);
  for (const syntax::NodePtr &k : n.kids)
    assignedInstances(*k, in, out);
}

// The family's invariant at one instance: its uses, at the family's own
// parameters, name that instance's buffer. It lands in the contract and
// the body of every function that holds the instance, in the module and
// in its importers, so the names it binds are renamed apart from that
// function's locals (#1306).
syntax::NodePtr Gen::instanceInvariant(const sema::StaticFamily &f,
                                       const std::string &key) {
  syntax::NodePtr p =
      syntax::clone(resolvedInvariant(cat("family ", f.name), *f.invariant));
  syntax::renameBindersApart(*p, "inv");
  std::function<void(syntax::NodePtr &)> go = [&](syntax::NodePtr &n) {
    if (n->kind == NodeKind::Name && n->flags == sema::kStaticRefFlag &&
        n->text == f.name) {
      n = syntax::makeNode(NodeKind::Name, n->loc, key);
      return;
    }
    for (syntax::NodePtr &k : n->kids)
      go(k);
  };
  go(p);
  return p;
}

// The scalars of the constant `e` at type `t`, in the order
// ScalarizeRecords gives its leaves, which a static's global starts with
// (#1254): an integer or bool literal, a record literal of constants, a
// constructor of a constant or of none (its tag, its payload's leaves,
// and zero for every other payload's), and `[]` for a slice, which
// starts empty.
bool Gen::constantLeaves(const Node &e, Type t,
                         llvm::SmallVectorImpl<int64_t> &out) {
  auto zeros = [&](Type u) {
    llvm::SmallVector<Type> leaves;
    transforms::recordLeaves(u, leaves);
    out.append(leaves.size(), 0);
  };
  auto notConstant = [&]() {
    fail(e,
         cat("a static's initial value is a constant of its type ", typeName(t),
             ": an integer or bool literal, a record of constants, a "
             "constructor of a constant or of none, or '[]' for a slice; a "
             "value computed at run time goes in the module's @init"));
    return false;
  };
  if (auto rt = mlir::dyn_cast<RecordType>(t); rt && types_.isVariant(t)) {
    // `C`, or `C v` with v a constant of C's payload.
    bool applied = e.kind == NodeKind::Apply && e.kids.size() == 2 &&
                   e.kids[0]->kind == NodeKind::Name;
    if (e.kind != NodeKind::Name && !applied)
      return notConstant();
    std::string name = applied ? e.kids[0]->text : e.text;
    name = name.substr(
        name.rfind('.') == std::string::npos ? 0 : name.rfind('.') + 1);
    const sema::Ctor *ctor = nullptr;
    for (const sema::Ctor *c : types_.ctorsOf(t))
      if (c->name == name)
        ctor = c;
    if (!ctor || bool(ctor->payload) != applied)
      return notConstant();
    for (auto [fname, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
      llvm::StringRef field = mlir::cast<mlir::StringAttr>(fname).getValue();
      if (field == "tag")
        out.push_back(ctor->tag);
      else if (applied && field == ctor->name) {
        if (!constantLeaves(*e.kids[1], ft, out))
          return false;
      } else
        zeros(ft);
    }
    return true;
  }
  if (auto rt = mlir::dyn_cast<RecordType>(t)) {
    if (e.kind != NodeKind::RecordLit)
      return notConstant();
    for (auto [i, fname, ft] :
         llvm::enumerate(rt.getFieldNames(), rt.getFieldTypes())) {
      // A spec field's leaves are erased by codegen; the proof of the
      // initial value (sema::moduleState) is what reads its value.
      if (rt.isSpecField(i)) {
        zeros(ft);
        continue;
      }
      const Node *v = nullptr;
      for (const syntax::NodePtr &k : e.kids)
        if (k->kind == NodeKind::FieldInit &&
            k->text == mlir::cast<mlir::StringAttr>(fname).getValue() &&
            !k->kids.empty())
          v = k->kids[0].get();
      if (!v)
        return notConstant();
      if (!constantLeaves(*v, ft, out))
        return false;
    }
    return true;
  }
  if (mlir::isa<SliceType>(t)) {
    if (e.kind != NodeKind::ListLit || !e.kids.empty())
      return notConstant();
    zeros(t);
    return true;
  }
  if (e.kind == NodeKind::BoolLit) {
    out.push_back(e.text == "true" ? 1 : 0);
    return true;
  }
  bool negative = e.kind == NodeKind::Neg && e.kids.size() == 1;
  const Node &lit = negative ? *e.kids[0] : e;
  if (lit.kind != NodeKind::IntLit)
    return notConstant();
  auto v = sema::parseIntLiteral(lit.text);
  if (!v)
    return notConstant();
  llvm::APInt x = negative ? -v->value : v->value;
  out.push_back(x.getSExtValue());
  return true;
}

// The family's type as IRGen sees it: the result type of the function
// that proves its initial value, which is in the program and so has
// had its region arguments erased (`hold program` is `hold`).
const Node &Gen::familyType(const sema::StaticFamily &f) {
  auto it = sigs_.find(std::string(sema::kInitPrefix) + f.name);
  if (it != sigs_.end() && it->second.item) {
    const Node &ret = *it->second.item->kids[1];
    if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
        ret.kids[0]->kind == NodeKind::Annot)
      return *ret.kids[0]->kids[1];
  }
  return *f.type;
}

// `borrowed inout mutable [T; 1]`, T the family's type at the instance.
Type Gen::instanceType(const sema::StaticFamily &f,
                       const StaticInstance &inst) {
  std::map<std::string, Type> scope;
  for (size_t i = 0; i < f.params.size() && i < inst.args.size(); ++i)
    scope[f.params[i]] = typeNow(inst.args[i]);
  auto saved = types_.replaceTypeScopes({});
  types_.pushTypeScope(scope);
  syntax::NodePtr annot = syntax::makeNode(NodeKind::Annot, f.loc);
  annot->add(
      syntax::makeNode(NodeKind::Modifiers, f.loc, "borrowed inout mutable"));
  syntax::NodePtr arr = syntax::makeNode(NodeKind::ArrayType, f.loc);
  arr->add(syntax::clone(familyType(f)));
  arr->add(syntax::makeNode(NodeKind::IntLit, f.loc, "1"));
  annot->add(std::move(arr));
  annot->add(syntax::makeNode(NodeKind::None, f.loc));
  Type t = types_.resolveAnnot(*keep(std::move(annot)));
  types_.replaceTypeScopes(std::move(saved));
  return t;
}

// Whether calls of `sig` pass it buffers of module state or of statics'
// instances, which it may write.
bool Gen::reachesStatics(const sema::FuncSig &sig) const {
  if (options_.moduleState && sig.item && !sema::statesTaken(*sig.item).empty())
    return true;
  const Options::StaticFootprints *fp = options_.footprints;
  if (!fp)
    return false;
  auto it = fp->footprint.find(sig.name);
  return it != fp->footprint.end() && !it->second.empty();
}

// `borrowed inout mutable [T; 1]`, the buffer of the module state `d`.
Type Gen::stateType(const sema::StateDecl &d) {
  auto saved = types_.replaceTypeScopes({});
  syntax::NodePtr annot = syntax::makeNode(NodeKind::Annot, d.loc);
  annot->add(
      syntax::makeNode(NodeKind::Modifiers, d.loc, "borrowed inout mutable"));
  syntax::NodePtr arr = syntax::makeNode(NodeKind::ArrayType, d.loc);
  arr->add(syntax::clone(*d.type));
  arr->add(syntax::makeNode(NodeKind::IntLit, d.loc, "1"));
  annot->add(std::move(arr));
  annot->add(syntax::makeNode(NodeKind::None, d.loc));
  Type t = types_.resolveAnnot(*keep(std::move(annot)));
  types_.replaceTypeScopes(std::move(saved));
  return t;
}

// A function takes the buffers of the module states it uses after its
// written parameters (sema::rewriteState lists them), then, in the second
// run, those of the instances it reaches. An entry wrapper binds their
// globals instead.
void Gen::ensureStaticParams(const sema::FuncSig &csig) {
  if (!options_.moduleState || csig.isGeneric() || !csig.item ||
      isStateEntry(*csig.item) ||
      // It has them already.
      llvm::any_of(csig.params,
                   [](const sema::Param &p) { return p.isStatic; }))
    return;
  auto &sig = const_cast<sema::FuncSig &>(csig);
  auto add = [&](const std::string &name, Type t, syntax::SourceLoc at) {
    sema::Param p;
    p.name = name;
    p.type = t;
    p.modifiers = "borrowed inout mutable";
    // A state of only spec-only values, such as a theory's sort, has no bytes
    // (ADR 0144, section 2): codegen erases its buffer.
    p.spec = noBytes(name, t);
    p.loc = at;
    p.isStatic = true;
    sig.params.push_back(std::move(p));
  };
  std::vector<std::string> taken = sema::statesTaken(*csig.item);
  for (const std::string &s : taken) {
    const sema::StateDecl &d = *options_.moduleState->states.at(s);
    if (Type t = stateType(d))
      add(s, t, d.loc);
  }
  const Options::StaticFootprints *fp = options_.footprints;
  if (!fp)
    return;
  auto it = fp->footprint.find(csig.name);
  if (it == fp->footprint.end())
    return;
  for (auto &[key, inst] : it->second) {
    const sema::StaticFamily *f = staticFamily(inst.family);
    if (!f || llvm::is_contained(taken, key) ||
        (!f->isState && isSessionEntry(*csig.item)))
      continue;
    if (Type t = instanceType(*f, inst))
      add(key, t, csig.item->loc);
  }
}

// The copy of `sig`'s item that IRGen generates when the module has
// statics of generic types: each use names its instance's buffer, and a
// function that takes buffers requires and ensures each instance's
// invariant and keeps it at every loop. `entry` gets the instances whose
// globals to bind: in the first run, those the function names; in the
// second, an entry wrapper's footprint.
bool Gen::prepareStatics(sema::FuncSig &sig,
                         std::map<std::string, StaticInstance> &entry) {
  const Node &orig = *sig.item;
  const std::map<std::string, StaticInstance> *fp = nullptr;
  if (options_.footprints)
    if (auto f = options_.footprints->footprint.find(sig.name);
        f != options_.footprints->footprint.end())
      fp = &f->second;
  std::map<std::string, StaticInstance> states; // a session entry's
  if (fp && isSessionEntry(orig)) {
    for (const auto &[key, inst] : *fp) {
      const sema::StaticFamily *f = staticFamily(inst.family);
      (f && f->isState ? states : entry).emplace(key, inst);
    }
    fp = &states;
  }
  // The states the function takes itself, whose invariants
  // sema::rewriteState has put in its contract. The first run notes the
  // ones that are threaded as statics, for the functions that call it.
  std::vector<std::string> taken = sema::statesTaken(orig);
  if (options_.collect) {
    std::map<std::string, StaticInstance> own;
    for (const std::string &s : taken)
      if (staticFamily(s))
        own.emplace(s, StaticInstance{s, {}});
    if (!own.empty()) {
      options_.collect->direct[sig.name].insert(own.begin(), own.end());
      std::set<std::string> &writes = options_.collect->directWrites[sig.name];
      assignedInstances(orig, own, writes);
      if (const Node *said = resultAttr(&orig, "changes");
          said && hasFlag(orig, "import"))
        for (const syntax::NodePtr &a : said->kids)
          if (std::string s = llvm::StringRef(a->text).trim('"').str();
              own.contains(s))
            writes.insert(s);
    }
    if (!sig.params.empty() && sig.params[0].name == kSelf)
      if (auto self = mlir::dyn_cast<RecordType>(sig.params[0].type))
        for (mlir::StringAttr field : self.getFieldNames())
          if (staticFamily(field.str()))
            options_.collect->captured[sig.name].insert(field.str());
    // A wrapper that holds their locks binds them, so its callers do not
    // reach them.
    for (const std::string &s : sema::statesLocked(orig))
      if (staticFamily(s))
        options_.collect->captured[sig.name].insert(s);
  }
  if (!fp && !hasStaticRef(orig))
    return true;
  auto saved = types_.replaceTypeScopes({});
  pushTypesOf(sig);
  syntax::NodePtr copy = syntax::clone(orig);
  std::map<std::string, StaticInstance> direct;
  bool ok = nameInstances(copy, direct);
  types_.replaceTypeScopes(std::move(saved));
  if (!ok)
    return false;
  if (options_.collect) {
    for (auto &[k, i] : direct)
      options_.collect->direct[sig.name].emplace(k, i);
    assignedInstances(*copy, direct, options_.collect->directWrites[sig.name]);
    entry = direct;
  } else if (fp && isStateEntry(orig)) {
    entry = *fp;
  } else if (fp) {
    Node &contracts = *copy->kids[2];
    const std::set<std::string> *wrote = nullptr;
    if (auto w = options_.footprints->writes.find(sig.name);
        w != options_.footprints->writes.end())
      wrote = &w->second;
    // sema::rewriteState gave a frame to each state that no name in the
    // function says it writes. The calls say more, such as a drop that
    // writes one or which overload a name means, so they decide.
    llvm::erase_if(contracts.kids, [&](const syntax::NodePtr &c) {
      return c->kind == NodeKind::Ensures &&
             c->kids[0]->flags == "state_frame" &&
             fp->count(c->kids[0]->kids[0]->kids[0]->text);
    });
    std::set<std::string> written;
    for (auto &[key, inst] : *fp)
      if (wrote && wrote->count(key))
        written.insert(key);
    if (copy->kids.size() > 3 && !written.empty())
      sema::eraseLoopFrames(*copy->kids[3], written);
    // An instance the function never assigns, itself or through a call,
    // keeps its value, as a module state it only reads does (#1254).
    for (auto &[key, inst] : *fp) {
      if (wrote && wrote->count(key))
        continue;
      syntax::NodePtr same = syntax::makeNode(NodeKind::Binary, orig.loc, "=");
      same->flags = "state_frame";
      const std::string &name = key;
      auto value = [&] {
        syntax::NodePtr i = syntax::makeNode(NodeKind::Index, orig.loc);
        i->add(syntax::makeNode(NodeKind::Name, orig.loc, name));
        i->add(syntax::makeNode(NodeKind::IntLit, orig.loc, "0"));
        return i;
      };
      same->add(value());
      syntax::NodePtr old = syntax::makeNode(NodeKind::Apply, orig.loc);
      old->add(syntax::makeNode(NodeKind::Name, orig.loc, "old"));
      old->add(value());
      same->add(std::move(old));
      syntax::NodePtr e = syntax::makeNode(NodeKind::Ensures, orig.loc);
      e->flags = sema::kStateClauseFlag;
      e->add(std::move(same));
      contracts.add(std::move(e));
    }
    for (auto &[key, inst] : *fp) {
      const sema::StaticFamily *f = staticFamily(inst.family);
      if (!f || !f->invariant || llvm::is_contained(taken, key))
        continue;
      syntax::NodePtr p = instanceInvariant(*f, key);
      // In an instance of a generic of any other module, this one
      // included, the invariant is the static's module's to keep: only its
      // functions write the static, and each requires and ensures it, so
      // the instance keeps it by calling them, and its generic's proof
      // still covers the rest.
      if (!sig.typeArgs.empty() && (!f->module.empty() || f->isState) &&
          fromModule(orig) != f->module)
        if (std::string span = spanOf(*p); !span.empty())
          staticSpans_[sig.name].push_back(std::move(span));
      syntax::NodePtr r = syntax::makeNode(NodeKind::Requires, p->loc);
      r->add(syntax::clone(*p));
      contracts.kids.insert(contracts.kids.begin(), std::move(r));
      syntax::NodePtr e = syntax::makeNode(NodeKind::Ensures, p->loc);
      e->flags = sema::kStateClauseFlag;
      if (std::string_view fn = sema::behindWrapper(orig.text);
          !fn.starts_with("__pia_"))
        e->text = cat("'", fn, "' keeps the invariant of '", inst.family, "'");
      e->add(syntax::clone(*p));
      contracts.add(std::move(e));
      if (copy->kids.size() > 3)
        sema::addLoopInvariant(*copy->kids[3], *p);
    }
    // An instance with a slot state is held across every loop too, as
    // each call in the loop requires and gives back (#1254).
    for (auto &[key, inst] : *fp) {
      const sema::StaticFamily *f = staticFamily(inst.family);
      auto arr = f ? mlir::dyn_cast_or_null<ArrayType>(instanceType(*f, inst))
                   : ArrayType();
      if (!arr || !stateHasSlot(arr.getElementType()) ||
          copy->kids.size() <= 3 || llvm::is_contained(taken, key))
        continue;
      syntax::NodePtr idx = syntax::makeNode(NodeKind::Index, orig.loc);
      idx->add(syntax::makeNode(NodeKind::Name, orig.loc, key));
      idx->add(syntax::makeNode(NodeKind::IntLit, orig.loc, "0"));
      syntax::NodePtr moved = syntax::makeNode(NodeKind::Apply, orig.loc);
      moved->flags = kHeldState;
      syntax::NodePtr fn = syntax::makeNode(NodeKind::Name, orig.loc, "#moved");
      fn->flags = "prelude";
      moved->add(std::move(fn));
      moved->add(std::move(idx));
      syntax::NodePtr held = syntax::makeNode(NodeKind::Binary, orig.loc, "=");
      held->add(std::move(moved));
      held->add(syntax::makeNode(NodeKind::BoolLit, orig.loc, "false"));
      sema::addLoopInvariant(*copy->kids[3], *held);
    }
  }
  sig.item = keep(std::move(copy));
  return true;
}

// The attribute `name` after a function's result type, or null.
const Node *Gen::resultAttr(const Node *item, llvm::StringRef name) {
  if (!item || item->kids.size() < 2)
    return nullptr;
  // An interface's entry, or a concept's requirement, has them by themselves.
  if (item->kids[1]->kind == NodeKind::Attrs) {
    for (const syntax::NodePtr &a : item->kids[1]->kids)
      if (a->kind == NodeKind::Attribute && a->text == name)
        return a.get();
    return nullptr;
  }
  for (const syntax::NodePtr &attrs : item->kids[1]->kids)
    if (attrs && attrs->kind == NodeKind::Attrs)
      for (const syntax::NodePtr &a : attrs->kids)
        if (a->kind == NodeKind::Attribute && a->text == name)
          return a.get();
  return nullptr;
}

bool Gen::saysReenters(const Node *item) {
  return resultAttr(item, "reenters") != nullptr ||
         (item && (stepsTask(*item) || hasFlag(*item, kSuspends)));
}

// The function being made runs code nobody can name.
void Gen::noteReenters() {
  if (Block *at = b_.getInsertionBlock())
    if (auto f = mlir::dyn_cast<mlir::func::FuncOp>(at->getParentOp())
                     ? mlir::cast<mlir::func::FuncOp>(at->getParentOp())
                     : at->getParentOp()->getParentOfType<mlir::func::FuncOp>())
      f->setAttr("pia.reenters", b_.getUnitAttr());
  if (options_.collect && !costSymbol_.empty())
    options_.collect->directReenters.insert(costSymbol_);
}

// `forall i, before i ==> used i`, of the names `before`, a value, and of the
// state `used`.
static NodePtr staysGiven(syntax::SourceLoc at, const std::string &before,
                          const std::string &used) {
  auto name = [&](const std::string &text) {
    return syntax::makeNode(NodeKind::Name, at, text);
  };
  auto of = [&](NodePtr names) {
    auto n = syntax::makeNode(NodeKind::Apply, at);
    n->add(name(syntax::kNamesAt));
    n->add(std::move(names));
    n->add(name("__pia_name"));
    return n;
  };
  auto now = syntax::makeNode(NodeKind::Index, at);
  now->add(name(used));
  now->add(syntax::makeNode(NodeKind::IntLit, at, "0"));
  auto stays = syntax::makeNode(NodeKind::Binary, at, "==>");
  stays->add(of(name(before)));
  stays->add(of(std::move(now)));
  auto all = syntax::makeNode(NodeKind::Quantifier, at, "forall");
  all->add(syntax::makeNode(NodeKind::Binder, at, "__pia_name"))
      ->add(syntax::makeNode(NodeKind::TypeName, at, "int"));
  all->add(std::move(stays));
  return all;
}

// The instances this function holds and a call of `sig` may change without
// taking: any of them, when the call may run such code, which may come
// back to them (ADR 0120), or those of the families an imported function
// says it changes (#1840). Each meets its invariant before the call, and
// is only known to meet it after.
bool Gen::shareStatics(const Node &n, const sema::FuncSig &sig, bool after) {
  const Options::StaticFootprints *fp = options_.footprints;
  if (!fp || contract_ || ghost_)
    return true;
  const bool any = fp->reenters.count(sig.name) != 0;
  auto changed = fp->changes.find(sig.name);
  auto its = fp->footprint.find(sig.name);
  // One whose `@changes` names a state says that itself.
  const bool silent = its != fp->footprint.end() && sig.item &&
                      !resultAttr(sig.item, "changes");
  if (!any && changed == fp->changes.end() && !silent)
    return true;
  auto mine = fp->footprint.find(costSymbol_);
  if (mine == fp->footprint.end())
    return true;
  Location l = loc(n);
  auto oblige = [&](Value p, const std::string &key, const char *what) {
    auto o =
        create<contract::ObligationOp>(l, contract::ObligationKind::assert_, p);
    o->setAttr("pia.claim",
               b_.getStringAttr(cat(
                   "'", key, "' ", what, " where '", sourceName(sig.name),
                   any ? "' may run code that uses it" : "' may change it")));
  };
  auto writes = fp->writes.find(sig.name);
  for (const auto &[key, inst] : mine->second) {
    const bool takes = its != fp->footprint.end() && its->second.contains(key);
    const bool used = llvm::StringRef(key).ends_with(syntax::kUsedSuffix);
    if (takes && (!silent || !used || writes == fp->writes.end() ||
                  !writes->second.contains(key)))
      continue;
    if (!takes && !any &&
        (changed == fp->changes.end() ||
         !changed->second.contains(inst.family)))
      continue;
    BindingPtr b = lookup(key);
    const sema::StaticFamily *f = staticFamily(inst.family);
    if (!b || !f)
      continue;
    auto arr = mlir::dyn_cast<ArrayType>(b->type);
    // A name that was given stays given, whatever ran (ADR 0144, section 4).
    Type names = used && arr ? arr.getElementType() : Type();
    auto staysUsed = [&] {
      const std::string before = "__pia_used_before";
      bind(before, usedBefore_.at(key), names, false);
      R p = genPredicate(*keep(staysGiven(n.loc, before, key)));
      if (p)
        derivedAssume(l, p->value);
      return p.has_value();
    };
    if (!after && used)
      usedBefore_[key] = create<LoadOp>(
          l, names, b->value, create<mlir::arith::ConstantIndexOp>(l, 0));
    if (takes) {
      if (after && !staysUsed())
        return false;
      continue;
    }
    if (after) {
      forgetBorrowers(l, b, Type());
      auto h = create<contract::HavocOthersOp>(l, b->value, b->value, Value(),
                                               Value(), Value(), Value());
      h->setAttr("pia.lent", b_.getUnitAttr());
      if (!assumeStateHeld(n, b->value, b->type, true))
        return false;
      if (used && !staysUsed())
        return false;
    } else if (arr && stateHasSlot(arr.getElementType())) {
      oblige(stateHeld(n, b->value), key, "holds its value");
    }
    if (f->invariant) {
      R p = genPredicate(*keep(instanceInvariant(*f, key)));
      if (!p)
        return false;
      if (after)
        derivedAssume(l, p->value);
      else
        oblige(p->value, key, "meets its invariant");
    }
    create<ShareOp>(l, b->value);
  }
  return true;
}

// Named by the module that owns the static, `module` or, when that is empty,
// this one, so every object that uses an instance names one global (ADR 0120,
// section 2).
std::string Gen::staticSymbol(const std::string &module,
                              const std::string &key) {
  std::string prefix = module.empty() ? moduleName_ : module;
  std::replace(prefix.begin(), prefix.end(), '.', '$');
  // An imported static's key carries its module's name already.
  std::string own = key;
  if (!module.empty() && llvm::StringRef(own).starts_with(cat(module, ".")))
    own = own.substr(module.size() + 1);
  std::string symbol =
      cat("__pia_static_", (prefix.empty() ? "" : cat(prefix, "$")));
  for (char c : own)
    symbol += std::isalnum(static_cast<unsigned char>(c)) || c == '.' ||
                      c == '_' || c == '$'
                  ? c
                  : '_';
  return symbol;
}

// Binds each instance to its global, whose value between calls into the
// module meets the family's invariant (the initial value was proved to,
// and every function that takes the buffer keeps it).
bool Gen::bindInstances(const Node &item,
                        const std::map<std::string, StaticInstance> &insts) {
  for (auto &[key, inst] : insts) {
    if (lookup(key))
      continue;
    const sema::StaticFamily *f = staticFamily(inst.family);
    if (f && f->isState) {
      if (!bindState(item, *options_.moduleState->states.at(key), false))
        return false;
      continue;
    }
    Type t = f ? instanceType(*f, inst) : Type();
    if (!t)
      return false;
    llvm::SmallVector<int64_t> scalars(f->init.begin(), f->init.end());
    if (f->initExpr &&
        !constantLeaves(*f->initExpr, mlir::cast<ArrayType>(t).getElementType(),
                        scalars))
      return false;
    llvm::SmallVector<mlir::Attribute> init;
    for (int64_t v : scalars)
      init.push_back(b_.getI64IntegerAttr(v));
    std::string symbol = staticSymbol(f ? f->module : "", key);
    auto op = create<StateOp>(loc(item), t, b_.getStringAttr(symbol),
                              b_.getArrayAttr(init));
    if (f->perThread)
      op->setAttr("pia.per_thread", b_.getStringAttr(key));
    if (f->invariant)
      op->setAttr("pia.starts",
                  b_.getStringAttr(
                      cat("definition of ", sema::kInitPrefix, inst.family)));
    BindingPtr b = bind(key, op.getResult(), t, true);
    b->modifiers = "borrowed inout mutable";
    b->writable = true;
    b->entry = op.getResult();
    b->state = true;
    b->lenders.push_back(regionBinding("program"));
    lendState(b);
    if (!assumeStateHeld(item, op.getResult(), t, true))
      return false;
    if (f->invariant) {
      R p = genPredicate(*keep(instanceInvariant(*f, key)));
      if (!p)
        return false;
      derivedAssume(loc(item), p->value);
    }
  }
  return true;
}

} // namespace pia::irgen
