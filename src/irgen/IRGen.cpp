#include "irgen/Gen.h"

namespace pia::irgen {

void loadDialects(mlir::MLIRContext &ctx) {
  ctx.loadDialect<PiaDialect, contract::ContractDialect, mlir::arith::ArithDialect,
                  mlir::func::FuncDialect, mlir::scf::SCFDialect>();
}

namespace {
mlir::OwningOpRef<mlir::ModuleOp>
generateOnce(const syntax::Node &program, std::string_view filename,
             mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
             const Options &options,
             std::vector<TypeTheoryReq> *discoveredTypeTheories = nullptr,
             bool copies = true);
mlir::OwningOpRef<mlir::ModuleOp>
generateWithTypeTheories(const syntax::Node &program, std::string_view filename,
                         mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
                         const Options &options);
mlir::OwningOpRef<mlir::ModuleOp>
generateInherited(const syntax::Node &programIn, std::string_view filename,
                  mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
                  const Options &options);

// The invariants of a module's states and statics, as sema::moduleState has
// them, by a key each, carried through a pass over the program as items.
struct StateInvariants : std::map<std::string, std::shared_ptr<Node>> {
  static StateInvariants of(const sema::ModuleState &ms) {
    StateInvariants out;
    for (const auto &[name, d] : ms.states)
      if (d->entryInvariant)
        out[cat("state ", name)] = syntax::clone(*d->entryInvariant);
    for (const auto &[name, f] : ms.families)
      if (f.invariant)
        out[cat("family ", name)] = syntax::clone(*f.invariant);
    return out;
  }
  void addTo(Node &program) const {
    for (const auto &[key, pred] : *this) {
      auto item = syntax::makeNode(NodeKind::Invariant, pred->loc, key);
      item->add(syntax::clone(*pred));
      program.kids.push_back(std::move(item));
    }
  }
  static StateInvariants takenFrom(Node &program) {
    StateInvariants out;
    llvm::erase_if(program.kids, [&](NodePtr &k) {
      if (k->kind != NodeKind::Invariant)
        return false;
      out[k->text] = std::move(k->kids[0]);
      return true;
    });
    return out;
  }
};

// Whether the file claims an interface it declares, so that a definition
// may take its contract from one (ADR 0077).
bool claimsOwnInterface(const syntax::Node &program) {
  bool header = false, iface = false;
  for (const syntax::NodePtr &item : program.kids) {
    header = header || item->kind == NodeKind::ModuleHeader;
    iface = iface || item->kind == NodeKind::Interface;
  }
  return header && iface;
}
}  // namespace

void Options::StaticFootprints::close() {
  footprint = direct;
  writes = directWrites;
  reenters = directReenters;
  changes = directChanges;
  for (bool changed = true; changed;) {
    changed = false;
    for (auto &[f, callees] : calls) {
      auto cap = captured.find(f);
      auto holds = [&](const std::string &k) {
        return cap != captured.end() && cap->second.count(k) > 0;
      };
      for (const std::string &c : callees) {
        if (c == f)
          continue;
        if (reenters.count(c))
          changed |= reenters.insert(f).second;
        if (binds.count(c))
          continue;
        if (auto it = footprint.find(c); it != footprint.end()) {
          std::map<std::string, Instance> add = it->second;
          for (auto &[k, i] : add)
            if (!holds(k))
              changed |= footprint[f].emplace(k, i).second;
        }
        if (auto it = writes.find(c); it != writes.end()) {
          std::set<std::string> add = it->second;
          for (const std::string &k : add)
            if (!holds(k))
              changed |= writes[f].insert(k).second;
        }
        if (auto it = changes.find(c); it != changes.end()) {
          std::set<std::string> add = it->second;
          for (const std::string &k : add)
            changed |= changes[f].insert(k).second;
        }
      }
    }
  }
  assigned = writes;
  for (const auto &[f, families] : changes)
    if (auto held = footprint.find(f); held != footprint.end())
      for (const auto &[k, i] : held->second)
        if (families.contains(i.family))
          assigned[f].insert(k);
  // The code that comes back may write whatever the function holds, and a
  // call may write the instances of a family it says it changes.
  for (const auto &[f, held] : footprint) {
    const bool any = reenters.count(f) != 0;
    auto said = changes.find(f);
    for (const auto &[k, i] : held)
      if (any || (said != changes.end() && said->second.count(i.family)))
        writes[f].insert(k);
  }
}

std::set<std::string>
Options::StaticFootprints::unreached(const std::set<std::string> &names,
                                     bool &rerun) const {
  std::set<std::string> reached, instances;
  for (const auto &[symbol, keys] : footprint) {
    llvm::StringRef rest = symbol;
    if (keys.empty() || !rest.consume_front(sema::kStatefulPrefix))
      continue;
    // `take(heap, usize)`, or an instance of a generic: `take#2<u8>`.
    size_t end = rest.find_first_of("(<#");
    std::string name = rest.substr(0, end).str();
    size_t args = rest.find_first_of("(<");
    bool instance = args != llvm::StringRef::npos && rest[args] == '<';
    (instance ? instances : reached).insert(name);
  }
  std::set<std::string> out;
  for (const std::string &name : names)
    if (!reached.count(name)) {
      out.insert(name);
      rerun |= instances.count(name) > 0;
    }
  return out;
}

mlir::OwningOpRef<mlir::ModuleOp> generate(const syntax::Node &programIn,
                                           std::string_view filename,
                                           mlir::MLIRContext &ctx,
                                           syntax::Diagnostics &diags,
                                           const Options &options) {
  loadDialects(ctx);
  // A definition that states no contract takes its interface's (ADR 0077),
  // before anything reads the definition's contract.
  if (!claimsOwnInterface(programIn))
    return generateInherited(programIn, filename, ctx, diags, options);
  syntax::NodePtr inherited = syntax::clone(programIn);
  syntax::inheritInterfaceTypes(*inherited, diags);
  if (diags.hasErrors())
    return nullptr;
  syntax::inheritInterfaceContracts(*inherited, diags);
  if (diags.hasErrors())
    return nullptr;
  return generateInherited(*inherited, filename, ctx, diags, options);
}

namespace {

// A generic type with a `with` theory-building metaprogram clause (ADR 0088,
// section 3), such as `let simd = let (t : type) (k : usize) => type { ... }
// with lanes_theory t k`.
struct WithTypeInfo {
  std::vector<std::string> params;
  std::vector<bool> isValue;
  const Node *withClause = nullptr;
};

std::map<std::string, WithTypeInfo> collectWithTypes(const syntax::Node &prog) {
  std::map<std::string, WithTypeInfo> out;
  for (const syntax::NodePtr &item : prog.kids) {
    if (!sema::isGenericTypeItem(*item))
      continue;
    const Node &lam = *item->kids[3];
    const Node &tv = *lam.kids.back();
    if (tv.kind != NodeKind::TypeValue || tv.kids.size() <= 3)
      continue;
    WithTypeInfo info;
    info.withClause = tv.kids[3].get();
    for (size_t i = 0; i + 1 < lam.kids.size(); ++i) {
      const Node &p = *lam.kids[i];
      info.params.push_back(p.kids[0]->text);
      const Node &annot = *p.kids[1];
      info.isValue.push_back(annot.kids[1]->kind != NodeKind::TypeKind);
    }
    out[item->text] = std::move(info);
  }
  return out;
}

std::string typeTheoryReqKey(const TypeTheoryReq &r) {
  std::string k = cat(r.generic, "<");
  for (size_t i = 0; i < r.args.size(); ++i)
    k += (i ? ", " : "") + r.args[i];
  return cat(k, ">");
}

// Substitutes `params` -> `args` inside a cloned `with` clause call.
void substituteWithArgs(Node &n, const WithTypeInfo &info,
                        const TypeTheoryReq &req) {
  if (n.kind == NodeKind::Name || n.kind == NodeKind::TypeName) {
    for (size_t i = 0; i < info.params.size() && i < req.args.size(); ++i) {
      if (n.text == info.params[i]) {
        if (req.isValue[i]) {
          n.kind = NodeKind::IntLit;
          n.text = req.args[i];
        } else {
          n.kind = NodeKind::Name;
          n.text = req.args[i];
        }
        return;
      }
    }
  }
  for (syntax::NodePtr &k : n.kids)
    substituteWithArgs(*k, info, req);
}

// Finds concrete applications of `with`-carrying generic types directly in the
// AST, so simple uses (`simd f32 4`) expand in a single pass.
void seedStaticTypeTheories(
    const Node &program, const std::map<std::string, WithTypeInfo> &withTypes,
    std::vector<TypeTheoryReq> &reqs, std::set<std::string> &seen) {
  std::set<std::string> knownTypes = {
      "u8",    "u16",   "u32", "u64", "i8",   "i16",  "i32", "i64",
      "usize", "isize", "f32", "f64", "bool", "unit", "int", "real"};
  for (const syntax::NodePtr &item : program.kids)
    if (sema::isTypeItem(*item))
      knownTypes.insert(item->text);

  syntax::preorder(program, [&](const Node &n) {
    if ((n.kind == NodeKind::TypeApp && n.kids.size() > 1 &&
         n.kids[0]->kind == NodeKind::TypeName) ||
        n.kind == NodeKind::TypeInst) {
      std::string head = n.kind == NodeKind::TypeApp ? n.kids[0]->text : n.text;
      auto it = withTypes.find(head);
      if (it != withTypes.end()) {
        size_t start = n.kind == NodeKind::TypeApp ? 1 : 0;
        size_t argc = n.kids.size() - start;
        if (argc == it->second.params.size()) {
          TypeTheoryReq req;
          req.generic = head;
          req.at = n.loc;
          bool ok = true;
          for (size_t i = 0; i < argc; ++i) {
            const Node &a = *n.kids[start + i];
            if (it->second.isValue[i]) {
              if (a.kind != NodeKind::IntLit) {
                ok = false;
                break;
              }
              req.args.push_back(a.text);
              req.isValue.push_back(true);
            } else {
              if ((a.kind != NodeKind::TypeName && a.kind != NodeKind::Name) ||
                  !knownTypes.count(a.text)) {
                ok = false;
                break;
              }
              req.args.push_back(a.text);
              req.isValue.push_back(false);
            }
          }
          if (ok && seen.insert(typeTheoryReqKey(req)).second)
            reqs.push_back(std::move(req));
        }
      }
    }
    return true;
  });
}

mlir::OwningOpRef<mlir::ModuleOp>
generateWithTypeTheories(const syntax::Node &program, std::string_view filename,
                         mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
                         const Options &options) {
  auto withTypes = collectWithTypes(program);
  if (withTypes.empty())
    return generateOnce(program, filename, ctx, diags, options);

  std::vector<TypeTheoryReq> reqs;
  std::set<std::string> seen;
  seedStaticTypeTheories(program, withTypes, reqs, seen);

  for (int iter = 0; iter < 4; ++iter) {
    syntax::NodePtr work = syntax::clone(program);
    if (!reqs.empty()) {
      for (const TypeTheoryReq &req : reqs) {
        auto it = withTypes.find(req.generic);
        if (it == withTypes.end())
          continue;
        syntax::NodePtr call = syntax::clone(*it->second.withClause);
        substituteWithArgs(*call, it->second, req);
        auto th = syntax::makeNode(NodeKind::Theory, req.at, "#type_theory");
        th->flags = "call";
        th->add(std::move(call));
        work->kids.push_back(std::move(th));
      }
      meta::Options metaOpts;
      metaOpts.reexpand = true;
      if (!meta::expand(*work, diags, metaOpts))
        return nullptr;
    }
    std::vector<TypeTheoryReq> discovered;
    syntax::Diagnostics scratch;
    auto module =
        generateOnce(*work, filename, ctx, scratch, options, &discovered);
    bool added = false;
    for (TypeTheoryReq &d : discovered)
      if (seen.insert(typeTheoryReqKey(d)).second) {
        reqs.push_back(std::move(d));
        added = true;
      }
    if (!added) {
      for (const syntax::Diagnostic &d : scratch.errors())
        diags.error(d.loc, d.message);
      return module;
    }
  }
  diags.error(program.loc,
              "generic type 'with' theories did not settle within 4 passes");
  return nullptr;
}

// A type's instance name, `Pia.Range.take_view<upto>`, as source,
// `(Pia.Range.take_view upto)`.
std::string instanceSource(llvm::StringRef name) {
  size_t open = name.find('<');
  if (open == llvm::StringRef::npos || !name.ends_with(">"))
    return name.str();
  std::string out = cat("(", name.take_front(open).str());
  llvm::StringRef args = name.drop_front(open + 1).drop_back(1);
  int depth = 0;
  size_t start = 0;
  for (size_t i = 0; i <= args.size(); ++i) {
    if (i < args.size() && args[i] == '<')
      ++depth;
    if (i < args.size() && args[i] == '>')
      --depth;
    if (i == args.size() || (args[i] == ',' && depth == 0)) {
      out += cat(" ", instanceSource(args.slice(start, i).trim()));
      start = i + 1;
    }
  }
  return cat(out, ")");
}

// What the frame of each generator and task of `programIn` keeps, as source:
// what its body in `module` reads after it stops and made before it.
std::optional<GeneratorFrames> frameSlots(const syntax::Node &programIn,
                                          mlir::ModuleOp module,
                                          syntax::Diagnostics &diags) {
  mlir::MLIRContext &ctx = *module.getContext();
  mlir::OwningOpRef<mlir::ModuleOp> flat = module.clone();
  // A generic one's proof is over types with no fields, named as its type
  // parameters. Each stands for one number here, of a range no other type
  // has, so that a value of it that the frame keeps is found as one.
  std::map<std::string, Type> marks;
  for (const syntax::NodePtr &item : programIn.kids)
    if (isGenerator(*item))
      for (const syntax::NodePtr &p : item->kids[0]->kids)
        if (sema::isTypeParam(*p) && !marks.count(p->text)) {
          llvm::APInt mark =
              llvm::APInt::getSignedMinValue(128) + (marks.size() + 1);
          marks[p->text] = IntType::get(&ctx, mark, mark);
        }
  if (!marks.empty()) {
    mlir::AttrTypeReplacer standIns;
    standIns.addReplacement([&](RecordType t) -> std::optional<Type> {
      auto it = marks.find(t.getName().str());
      if (it == marks.end() || !t.getFieldTypes().empty())
        return std::nullopt;
      return it->second;
    });
    standIns.recursivelyReplaceElementsIn(*flat, /*replaceAttrs=*/true,
                                          /*replaceLocs=*/false,
                                          /*replaceTypes=*/true);
  }
  if (mlir::failed(transforms::scalarizeRecords(*flat))) {
    diags.error(programIn.loc, "a generator's records could not be split");
    return std::nullopt;
  }
  transforms::eraseProofs(*flat);
  GeneratorFrames frames;
  for (const syntax::NodePtr &item : programIn.kids) {
    if (!isGenerator(*item) && !isTask(*item))
      continue;
    const std::string proof =
        isTask(*item) ? item->text : generatorBody(item->text);
    auto body = flat->lookupSymbol<mlir::func::FuncOp>(proof);
    if (!body)
      body =
          flat->lookupSymbol<mlir::func::FuncOp>(cat("definition of ", proof));
    std::optional<transforms::GeneratorError> error;
    if (!body) {
      // One proved at each instance has no body over its type parameters,
      // whose names the slots of its frame need.
      for (auto f : flat->getOps<mlir::func::FuncOp>())
        if (f.getSymName().starts_with(cat(proof, "<")))
          if (auto kept = transforms::generatorSlots(f, error);
              !kept || !kept->empty()) {
            diags.error(item->loc,
                        cat("'", item->text,
                            "' cannot be proved once for every type, so its "
                            "frame cannot keep a local across a 'yield' yet; "
                            "write it for one type"));
            break;
          }
      continue;
    }
    auto kept = transforms::generatorSlots(body, error);
    if (!kept) {
      syntax::SourceLoc at = item->loc;
      mlir::Location where = error->loc;
      if (auto n = mlir::dyn_cast<mlir::NameLoc>(where))
        where = n.getChildLoc();
      if (auto l = mlir::dyn_cast<mlir::FileLineColLoc>(where)) {
        // Its node knows where the line starts in the text, to quote it.
        syntax::preorder(*item, [&](const Node &n) {
          if (n.loc.line == l.getLine() && n.loc.column == l.getColumn())
            at = n.loc;
          return true;
        });
        at.line = l.getLine();
        at.column = l.getColumn();
      }
      diags.error(at, error->message);
      continue;
    }
    auto spelled = [&](auto &&self, Type t) -> std::string {
      if (auto a = mlir::dyn_cast<ArrayType>(t))
        return cat("[", self(self, a.getElementType()), "; ", a.getLength(),
                   "]");
      if (auto a = mlir::dyn_cast<SliceType>(t))
        return cat("[", self(self, a.getElementType()), "]");
      auto mark = llvm::find_if(marks, [&](auto &m) { return m.second == t; });
      return mark != marks.end() ? mark->first : sema::typeName(t);
    };
    for (Type t : *kept)
      frames[item->text].push_back(spelled(spelled, t));
  }
  if (diags.hasErrors())
    return std::nullopt;
  return frames;
}

// A program with stackless generators and tasks (#77, Generators.h). A first
// run, with frames that keep nothing, finds what each has to keep, and the
// second declares a slot for each. A frame may keep another, as a task does
// that spawned one there was no memory for, and is then as large as that one
// turned out to be: so until no frame grows.
mlir::OwningOpRef<mlir::ModuleOp>
generateGenerators(const syntax::Node &programIn, std::string_view filename,
                   mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
                   const Options &options) {
  GeneratorFrames frames;
  size_t most = 1 + llvm::count_if(programIn.kids, [](const auto &item) {
                  return isGenerator(*item) || isTask(*item);
                });
  for (size_t run = 0;; ++run) {
    syntax::NodePtr program = syntax::clone(programIn);
    expandGenerators(*program, run ? &frames : nullptr, diags);
    if (diags.hasErrors())
      return nullptr;
    auto module = generateInherited(*program, filename, ctx, diags, options);
    if (!module || diags.hasErrors())
      return nullptr;
    std::optional<GeneratorFrames> now = frameSlots(programIn, *module, diags);
    if (!now)
      return nullptr;
    if (*now == frames)
      return module;
    if (run == most) {
      for (const syntax::NodePtr &item : programIn.kids)
        if ((isGenerator(*item) || isTask(*item)) &&
            (*now)[item->text] != frames[item->text]) {
          diags.error(item->loc,
                      cat("the frame of '", taskName(item->text),
                          "' would hold a frame of its own, so it has no size; "
                          "let that one go before the next stop"));
          break;
        }
      return nullptr;
    }
    frames = std::move(*now);
  }
}

// Where the type arguments start in `name`, an instance of the generic `fn`,
// or 0 where it is not one. A module that boxes types as several concepts has
// a generic of each name for each, and all but the first are numbered:
// `widen<t>`, `widen#2<t>` (#2312).
size_t instanceArgs(llvm::StringRef name, llvm::StringRef fn) {
  llvm::StringRef rest = name;
  if (!rest.consume_front(fn))
    return 0;
  if (rest.consume_front("#"))
    rest = rest.drop_while(llvm::isDigit);
  return rest.consume_front("<") ? name.size() - rest.size() : 0;
}

mlir::OwningOpRef<mlir::ModuleOp>
generateInherited(const syntax::Node &programIn, std::string_view filename,
                  mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
                  const Options &options) {
  if (mentionsSuspends(programIn)) {
    syntax::NodePtr waiting = syntax::clone(programIn);
    expandWaits(*waiting, diags);
    if (diags.hasErrors())
      return nullptr;
    return generateInherited(*waiting, filename, ctx, diags, options);
  }
  checkListedGenerators(programIn, diags);
  if (diags.hasErrors())
    return nullptr;
  if (llvm::any_of(programIn.kids, [](const syntax::NodePtr &item) {
        return isGenerator(*item) || isTask(*item);
      })) {
    return generateGenerators(programIn, filename, ctx, diags, options);
  }
  if (!hasErasedBoxes(programIn))
    return generateWithTypeTheories(programIn, filename, ctx, diags, options);
  // A box over a concept (ADR 0046) becomes its own record and theory. A
  // first pass, with a stand-in for the box, finds the types the module
  // widens to each concept; the second makes `box C` one cache line of the
  // target (the cache-line amendment), with a pack function and thunks for
  // each of those types.
  syntax::NodePtr first = syntax::clone(programIn);
  expandErasedBoxes(*first, options.source, diags);
  if (diags.hasErrors()) return nullptr;
  std::map<std::string, std::vector<std::string>> widened;
  // The views too large for a box's line on every target, which spill to
  // the heap (ADR 0105, views as boxes).
  ViewFacts facts;
  {
    syntax::Diagnostics scratch;
    std::vector<Options::ViewWiden> views;
    Options firstOptions = options;
    firstOptions.viewWidens = &views;
    firstOptions.droppedInBoxes = &facts.dropped;
    auto module =
        generateWithTypeTheories(*first, filename, ctx, scratch, firstOptions);
    for (const Options::ViewWiden &w : views) {
      if (w.bytes > kViewInlineBytes)
        facts.spills[w.box.substr(4)].emplace(instanceSource(w.type), w.at);
      if (w.lent)
        facts.lent[w.box.substr(4)].insert(instanceSource(w.type));
    }
    if (scratch.hasErrors() || !module) {
      for (const syntax::Diagnostic &d : scratch.errors())
        diags.error(d.loc, d.message);
      return nullptr;
    }
    for (auto f : module->getOps<mlir::func::FuncOp>()) {
      llvm::StringRef name = f.getSymName();
      // `make_in` also returns its `inout` maker.
      if (!name.ends_with(">") || f.getNumResults() == 0 ||
          (f.getNumResults() != 1 && !instanceArgs(name, "make_in")))
        continue;
      // `widen` returns the box; `make`, through the lease, a result whose
      // value is the box (the 2026-11-30 amendment).
      RecordType rt;
      size_t open = 0;
      if (size_t at = instanceArgs(name, "widen")) {
        rt = mlir::dyn_cast<RecordType>(f.getFunctionType().getResult(0));
        open = at;
      } else if (size_t at = instanceArgs(name, "make_in")) {
        // In a shared allocator (ADR 0120, step 9): a `box_in_C`, whose
        // box is its field `b`; the boxed type is the first argument.
        if (auto r =
                mlir::dyn_cast<RecordType>(f.getFunctionType().getResult(0)))
          for (Type field : r.getFieldTypes())
            if (auto fr = mlir::dyn_cast<RecordType>(field);
                fr && fr.getName().starts_with("box_in_"))
              for (Type inner : fr.getFieldTypes())
                if (auto ir = mlir::dyn_cast<RecordType>(inner);
                    ir && ir.getName().starts_with("box_") &&
                    !ir.getName().starts_with("box_in_"))
                  rt = ir;
        open = at;
        if (rt) {
          std::string args = name.drop_front(open).drop_back(1).str();
          int depth = 0;
          for (size_t i = 0; i < args.size(); ++i) {
            if (args[i] == '<')
              ++depth;
            if (args[i] == '>')
              --depth;
            if (args[i] == ',' && depth == 0) {
              name = name.take_front(open + i + 1);
              break;
            }
          }
        }
      } else if (size_t at = instanceArgs(name, "make")) {
        if (auto r =
                mlir::dyn_cast<RecordType>(f.getFunctionType().getResult(0)))
          for (Type field : r.getFieldTypes())
            if (auto fr = mlir::dyn_cast<RecordType>(field);
                fr && fr.getName().starts_with("box_"))
              rt = fr;
        open = at;
      }
      if (!rt || !rt.getName().starts_with("box_")) continue;
      std::string t = name.drop_front(open).drop_back(1).str();
      // `view e` boxes views of any type, an adaptor's instance among
      // them, written back as source (ADR 0105, views as boxes).
      if (rt.getName().starts_with("box_view_")) {
        auto &ts = widened[rt.getName().drop_front(4).str()];
        std::string text = instanceSource(t);
        if (!llvm::is_contained(ts, text))
          ts.push_back(text);
        continue;
      }
      if (t.find_first_of("<>, ") != std::string::npos) {
        diags.error(programIn.loc,
                    cat("a box over a concept holds named types for now, and '",
                        t, "' is an instance of a generic one (ADR 0046)"));
        return nullptr;
      }
      // box_C: the concept is the name after `box_`.
      std::string c = rt.getName().drop_front(4).str();
      auto &ts = widened[c];
      if (!llvm::is_contained(ts, t)) ts.push_back(t);
    }
  }
  std::map<std::string, std::vector<std::string>> byConcept;
  for (const auto &[key, ts] : widened)
    if (llvm::StringRef(key).starts_with("view_"))
      byConcept[key] = ts;
  for (const syntax::NodePtr &item : programIn.kids)
    if (syntax::isConceptItem(*item)) {
      std::string m;
      for (char ch : item->text) m += (ch == '.' ? '_' : ch);
      if (auto w = widened.find(m); w != widened.end())
        byConcept[item->text] = w->second;
    }
  syntax::NodePtr second = syntax::clone(programIn);
  int words = targetModelFor(options.triple) == "arm64_macos" ? 16 : 8;
  expandErasedBoxes(*second, options.source, diags, &byConcept, words, &facts);
  if (diags.hasErrors()) return nullptr;
  return generateWithTypeTheories(*second, filename, ctx, diags, options);
}

// Generates `source`. A call that may keep what it is given is judged by its
// function's body (Gen::keeps), which may come later, as an instance does, or
// be the caller's own. Where that decides whether the program is refused, a
// second run is told what the first one found.
mlir::OwningOpRef<mlir::ModuleOp>
runSettled(const syntax::Node &source, std::string_view filename,
           mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
           const Options &options, std::vector<TypeTheoryReq> *requests,
           llvm::function_ref<void(Gen &)> prepare) {
  const size_t said = diags.count();
  auto size = [](const auto *list) { return list ? list->size() : 0; };
  const size_t asked = size(requests), widened = size(options.viewWidens),
               embedded = size(options.resolvedEmbeds),
               explained = size(options.explanations);
  std::map<Gen::Argument, Gen::Keeps> known;
  {
    Gen gen(ctx, filename, diags, options);
    gen.setTypeTheoryRequests(requests);
    prepare(gen);
    auto module = gen.run(source);
    if (!module || !gen.leftKeptOpen())
      return module;
    known = gen.settleKept();
  }
  diags.truncate(said);
  auto cut = [](auto *list, size_t to) {
    if (list)
      list->erase(list->begin() + to, list->end());
  };
  cut(requests, asked);
  cut(options.viewWidens, widened);
  cut(options.resolvedEmbeds, embedded);
  cut(options.explanations, explained);
  Gen gen(ctx, filename, diags, options);
  gen.setTypeTheoryRequests(requests);
  gen.setKnownKept(std::move(known));
  prepare(gen);
  return gen.run(source);
}

mlir::OwningOpRef<mlir::ModuleOp>
generateOnce(const syntax::Node &program, std::string_view filename,
             mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
             const Options &options,
             std::vector<TypeTheoryReq> *discoveredTypeTheories, bool copies) {
  // Region parameters (ADR 0042, step 2) are erased into marks first.
  syntax::NodePtr erased;
  RegionInfo regions;
  if (hasRegions(program)) {
    erased = syntax::clone(program);
    eraseRegions(*erased, diags, regions);
    if (diags.hasErrors()) return nullptr;
  }
  // A program that names `Target` gets the built-in theory and the model
  // of the target it is compiled for (ADR 0049).
  syntax::NodePtr targeted;
  std::map<std::string, std::string> targetOf;
  if (usesTargetTheory(erased ? *erased : program)) {
    targeted = syntax::clone(erased ? *erased : program);
    if (!addTargetTheory(*targeted, options.triple, diags, &targetOf,
                         options.targetValues))
      return nullptr;
  }
  // And one that names `Memory` gets RC11 (ADR 0052, section 4).
  if (usesMemoryTheory(targeted ? *targeted : erased ? *erased : program)) {
    if (!targeted)
      targeted = syntax::clone(erased ? *erased : program);
    if (!addMemoryTheory(*targeted, diags))
      return nullptr;
  }
  const syntax::Node &source = targeted ? *targeted
                               : erased ? *erased
                                        : program;
  // Theories (ADR 0036) become ordinary items with qualified names.
  if (hasTheories(source) || hasRefinements(source)) {
    syntax::NodePtr flat = syntax::clone(source);
    TheoryInfo info;
    info.copies = copies;
    info.runsModels = options.runsModels;
    std::vector<Refinement> refinements = expandRefinements(*flat, diags);
    if (diags.hasErrors())
      return nullptr;
    // The functions that implement a theory are copied into its model, where
    // a wrong one has a counterexample.
    if (copies)
      for (const Refinement &r : refinements)
        for (const Refinement::Operation &o : r.operations)
          info.implementing[o.function] = r.sort.substr(0, r.sort.rfind('.'));
    // The states' invariants name its functions too, and are not among the
    // items (#2415).
    const size_t written = flat->kids.size();
    if (options.moduleState)
      StateInvariants::of(*options.moduleState).addTo(*flat);
    const bool invariants = flat->kids.size() != written;
    flattenTheories(*flat, diags, &info);
    if (diags.hasErrors()) return nullptr;
    StateInvariants resolved;
    if (invariants)
      resolved = StateInvariants::takenFrom(*flat);
    const bool copied = copies && !info.witnesses.empty();
    info.targetOf = std::move(targetOf);
    // Trust grants, `import T trusting`, for --trust-report.
    llvm::SmallVector<mlir::Attribute> grants;
    for (const auto &[theory, at] : info.trusting)
      grants.push_back(
          mlir::StringAttr::get(&ctx, cat(theory, " ", std::string(filename),
                                          ":", at.line, ":", at.column)));
    // What refines each theory, for --trust-report and the certificate:
    // the type, the sort, where, and each of the theory's functions with
    // the one that implements it, or none if it is only specified.
    llvm::SmallVector<mlir::Attribute> refines;
    for (const Refinement &r : refinements) {
      llvm::SmallVector<mlir::Attribute> parts;
      for (const std::string &s :
           {r.type, r.sort,
            cat(std::string(filename), ":", r.loc.line, ":", r.loc.column)})
        parts.push_back(mlir::StringAttr::get(&ctx, s));
      for (const Refinement::Operation &o : r.operations)
        for (const std::string &s :
             {o.name, o.function, std::string(o.foreign ? "trusted" : "")})
          parts.push_back(mlir::StringAttr::get(&ctx, s));
      for (const std::string &name : r.specOnly)
        for (const std::string &s : {name, std::string(), std::string()})
          parts.push_back(mlir::StringAttr::get(&ctx, s));
      refines.push_back(mlir::ArrayAttr::get(&ctx, parts));
    }
    // The `@reference` models, for --trust-report.
    llvm::SmallVector<mlir::Attribute> references;
    for (const TheoryInfo::Reference &r : info.references)
      references.push_back(mlir::StringAttr::get(
          &ctx, cat(r.theory, " ", r.model, " ", std::string(filename), ":",
                    r.loc.line, ":", r.loc.column)));
    const size_t before = diags.count();
    const size_t requests =
        discoveredTypeTheories ? discoveredTypeTheories->size() : 0;
    auto module = runSettled(*flat, filename, ctx, diags, options,
                             discoveredTypeTheories, [&](Gen &gen) {
                               gen.setTheoryInfo(info);
                               gen.setStateInvariants(resolved);
                               gen.setRegionInfo(regions);
                               gen.setTrusted(isTrustedFile(program));
                             });
    // A copy in a model only explains a failed goal, and may be refused
    // where the program is not, such as when it makes a value of a type that
    // holds the theory's sort (#1807) or when an adapter names the type it
    // is over a copy of; an error in a function shows again in
    // its copy too. So only what the program says without them counts.
    if (copied && diags.count() > before) {
      diags.truncate(before);
      if (discoveredTypeTheories)
        discoveredTypeTheories->erase(discoveredTypeTheories->begin() +
                                          requests,
                                      discoveredTypeTheories->end());
      return generateOnce(program, filename, ctx, diags, options,
                          discoveredTypeTheories, /*copies=*/false);
    }
    if (module && !grants.empty())
      (*module)->setAttr("pia.trusting", mlir::ArrayAttr::get(&ctx, grants));
    if (module && !references.empty())
      (*module)->setAttr("pia.references",
                         mlir::ArrayAttr::get(&ctx, references));
    if (module && !refines.empty())
      (*module)->setAttr("pia.refines", mlir::ArrayAttr::get(&ctx, refines));
    return module;
  }
  return runSettled(source, filename, ctx, diags, options,
                    discoveredTypeTheories, [&](Gen &gen) {
                      gen.setRegionInfo(regions);
                      gen.setTrusted(isTrustedFile(program));
                    });
}
} // namespace

void findFootprints(syntax::Node &program, std::string_view filename,
                    mlir::MLIRContext &ctx, const Options &options,
                    const sema::ModuleState &state,
                    Options::StaticFootprints &footprints) {
  Options first = options;
  first.collect = &footprints;
  first.explanations = nullptr;
  first.explainLine = 0;
  first.resolvedEmbeds = nullptr;
  auto run = [&] {
    footprints = {};
    syntax::Diagnostics ignored; // the next run reports them
    generate(program, filename, ctx, ignored, first);
    footprints.close();
  };
  run();
  bool rerun = false;
  sema::dropWrappers(program, footprints.unreached(state.maybeWrapped, rerun));
  if (rerun)
    run();
}

}  // namespace pia::irgen
