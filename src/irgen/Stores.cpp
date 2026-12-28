// Which arguments a call may keep (ADR 0141, section 4): a parameter that
// borrows from `program` may be kept in a module state for good, and its type
// says no more. Once a function is generated, its body does: this follows what
// each such parameter was given to everything that may hold it. What it cannot
// follow, it takes to be kept.
#include "irgen/Gen.h"

#include "mlir/Dialect/Arith/IR/Arith.h"

#include "syntax/Interfaces.h"
#include "syntax/Stores.h"

namespace pia::irgen {

// Whether a `t` may hold a slice or a way to one: all but plain numbers.
static bool mayCarry(Type t) {
  return !t.isIntOrIndexOrFloat() && !mlir::isa<IntType>(t);
}

// What the body of `fn`, which is `sig`, does with the argument for its
// parameter `param`: whether it keeps it itself, and the parameters of others
// that it gives it to.
Gen::Stored Gen::storedBy(mlir::func::FuncOp fn, const sema::FuncSig &sig,
                          unsigned param) {
  Stored out;
  llvm::SmallVector<Value> work;
  llvm::DenseSet<Value> seen;
  auto follow = [&](Value v) {
    if (mayCarry(v.getType()) && seen.insert(v).second)
      work.push_back(v);
  };
  // Which parameter each value that the function returns is the new value of.
  llvm::SmallVector<std::optional<size_t>> given;
  if (sig.result && !isUnit(sig.result))
    given.push_back(std::nullopt);
  for (size_t i : threaded(sig))
    given.push_back(i);

  auto uses = [&](mlir::OpOperand &use) {
    mlir::Operation *op = use.getOwner();
    unsigned at = use.getOperandNumber();
    if (op->hasAttr("pia.in_contract") || op->hasAttr("pia.in_ghost") ||
        mlir::isa<contract::ContractDialect>(op->getDialect()) ||
        mlir::isa<mlir::UnrealizedConversionCastOp, LenOp, DebugLocalOp>(op))
      return true;
    if (mlir::isa<SliceOp, FieldOp, RecordOp, LoadOp, mlir::arith::SelectOp>(
            op)) {
      follow(op->getResult(0));
      return true;
    }
    // A `cast` views it by its address, which nothing else may have.
    if (mlir::isa<AddressOp>(op)) {
      for (mlir::Operation *from : op->getResult(0).getUsers())
        for (Value address : from->getResults())
          for (mlir::Operation *view : address.getUsers()) {
            if (view->getNumResults() != 1 ||
                castSource(view->getResult(0)) != use.get())
              return false;
            follow(view->getResult(0));
          }
      return llvm::all_of(
          op->getResult(0).getUsers(),
          [](mlir::Operation *from) { return mlir::isa<FromIndexOp>(from); });
    }
    if (auto store = mlir::dyn_cast<StoreOp>(op))
      return store.getValue() != use.get();
    if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
      if (at < loop.getNumControlOperands())
        return false;
      unsigned i = at - loop.getNumControlOperands();
      follow(loop.getRegionIterArg(i));
      follow(loop.getResult(i));
      return true;
    }
    if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
      follow(loop.getBeforeArguments()[at]);
      return true;
    }
    if (mlir::isa<mlir::scf::ConditionOp>(op)) {
      auto loop = mlir::cast<mlir::scf::WhileOp>(op->getParentOp());
      if (at == 0)
        return false;
      follow(loop.getAfterArguments()[at - 1]);
      follow(loop.getResult(at - 1));
      return true;
    }
    if (mlir::isa<mlir::scf::YieldOp>(op)) {
      mlir::Operation *in = op->getParentOp();
      if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(in)) {
        follow(loop.getBeforeArguments()[at]);
        return true;
      }
      if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(in))
        follow(loop.getRegionIterArg(at));
      else if (!mlir::isa<mlir::scf::IfOp>(in))
        return false;
      follow(in->getResult(at));
      return true;
    }
    // Its caller has a parameter's new value where the old one was. What else
    // the function returns may be kept by whoever it is given to.
    if (mlir::isa<mlir::func::ReturnOp>(op))
      return at < given.size() && given[at] == size_t(param);
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      auto it = sigs_.find(call.getCallee().str());
      if (it == sigs_.end() || at >= it->second.params.size() ||
          call->hasAttr("pia.overload_candidates") ||
          call->hasAttr("pia.lends_on"))
        return false;
      const sema::FuncSig &callee = it->second;
      const sema::Param &p = callee.params[at];
      if (p.spec || (callee.item && (hasFlag(*callee.item, "spec") ||
                                     hasFlag(*callee.item, "lemma"))))
        return true;
      out.through.insert({it->first, at});
      // The call may put it in what it returns, or in a buffer that it writes.
      // What it leaves in a state it keeps.
      for (Value r : call.getResults())
        follow(r);
      return llvm::none_of(
          llvm::enumerate(callee.params), [&](const auto &other) {
            const sema::Param &q = other.value();
            return other.index() != at && !q.spec && writes(q) && q.type &&
                   mlir::isa<ArrayType, SliceType>(q.type) && mayFill(q.type) &&
                   !isStateParam(q);
          });
    }
    return false;
  };

  follow(fn.getArgument(param));
  while (!work.empty() && !out.kept)
    for (mlir::OpOperand &use : work.pop_back_val().getUses())
      if (!uses(use)) {
        out.kept = true;
        break;
      }
  return out;
}

// Whether `p` is the hidden parameter for a module's state.
bool Gen::isStateParam(const sema::Param &p) const {
  return p.isStatic || (options_.moduleState &&
                        options_.moduleState->states.contains(p.name));
}

// Whether the body of `fn` is in another module or in C. What stands for it
// here holds its contract alone.
static bool elsewhere(mlir::func::FuncOp fn) {
  return fn.isDeclaration() || fn->hasAttr("pia.extern") ||
         fn->hasAttr(PiaDialect::getImportAttrName());
}

// Whether `item` is a declaration of a C function.
static bool foreign(const Node &item) {
  if (item.kids.size() < 4)
    return false;
  const Node &body = *item.kids[3];
  return body.kind == NodeKind::Apply && !body.kids.empty() &&
         body.kids[0]->kind == NodeKind::Name && body.kids[0]->text == "extern";
}

// Whether a function whose body is elsewhere may keep the argument for `p`:
// where it may last as long as the program does (#1941), unless the function
// says that it does not.
Gen::Stored Gen::saidOf(const sema::FuncSig &sig, const sema::Param &p) {
  Stored out;
  out.kept = llvm::is_contained(p.regions, "program");
  if (out.kept && sig.item && sig.item->kids.size() > 1)
    for (const syntax::NodePtr &attrs : sig.item->kids[1]->kids)
      if (attrs && attrs->kind == NodeKind::Attrs)
        if (auto mark = syntax::storesMark(*attrs)) {
          out.kept = mark->kept.contains(p.name);
          out.derived = mark->derived && !out.kept;
        }
  return out;
}

// The function being made is accepted at `at` only by `marks`.
void Gen::relyOn(const std::set<Argument> &marks, const Node &at) {
  if (options_.relied)
    for (const Argument &m : marks)
      if (auto sig = sigs_.find(m.first);
          sig != sigs_.end() && sig->second.item)
        options_.relied->try_emplace(
            {sig->second.item->text, m.second},
            Options::ReliedMark{sig->second.params[m.second].name, at.loc});
}

// Holds each function to what it says that it does not keep: by `@stores` on
// its definition, or on its entry in an interface, where piac may have
// written it from the source alone.
void Gen::checkStores(const Node &program) {
  auto hold = [&](const sema::FuncSig &sig, size_t i, const Node &at,
                  const std::string &name, bool derived) {
    if (i >= sig.params.size() ||
        !llvm::is_contained(sig.params[i].regions, "program"))
      return;
    // One that is never called is not declared, but still says it.
    auto fn = module_.lookupSymbol<mlir::func::FuncOp>(sig.name);
    Keeps does;
    if (fn)
      does = keeps({sig.name, unsigned(i)}).value_or(Keeps{true, {}});
    else if (sig.item && foreign(*sig.item))
      does.kept = saidOf(sig, sig.params[i]).kept;
    if (!does.kept)
      relyOn(does.by, at);
    if (!does.kept)
      return;
    const std::string &x = sig.params[i].name;
    if (derived)
      fail(at, cat("a call of '", name, "' may keep '", x,
                   "' in a module state, and piac did not see it in the "
                   "source: write @stores(\"",
                   x, "\") after its type in the interface"));
    else
      fail(at, cat("'", name, "' says by @stores that it does not keep '", x,
                   "', but it may keep it in a module state"));
  };
  for (const syntax::NodePtr &item : program.kids) {
    if (item->kind == NodeKind::LetItem) {
      const Node *mark = resultAttr(item.get(), "stores");
      if (!mark)
        continue;
      auto says = syntax::storesMark(*item->kids[1]->kids.back());
      std::set<std::string> names;
      for (const auto &[symbol, sig] : sigs_)
        if (sig.item == item.get())
          for (size_t i = 0; i < sig.params.size(); ++i) {
            names.insert(sig.params[i].name);
            if (says && !says->kept.contains(sig.params[i].name))
              hold(sig, i, *mark, item->text, false);
          }
      if (says && !names.empty())
        for (const std::string &x : says->kept)
          if (!names.contains(x))
            fail(*mark, cat("@stores names '", x,
                            "', which is no parameter of '", item->text, "'"));
    }
    if (item->kind != NodeKind::Interface)
      continue;
    for (const syntax::NodePtr &k : item->kids) {
      if (k->kind != NodeKind::SigVal || !k->flags.empty() ||
          k->kids.size() < 2)
        continue;
      auto says = syntax::storesMark(*k->kids[1]);
      const std::map<size_t, bool> *found = nullptr;
      if (!says && options_.keeps)
        if (auto it = options_.keeps->find(k->text);
            it != options_.keeps->end())
          found = &it->second.keeps;
      if (!says && !found)
        continue;
      std::set<size_t> notKept;
      size_t i = 0;
      std::set<std::string> names;
      for (const Node *t = k->kids[0]->kids[1].get();
           t->kind == NodeKind::ArrowType; t = t->kids[1].get(), ++i) {
        const std::string &x = t->kids[0]->text;
        names.insert(x);
        if (says ? !says->kept.contains(x)
                 : found->count(i) != 0 && !found->at(i))
          notKept.insert(i);
      }
      if (says)
        for (const std::string &x : says->kept)
          if (!names.contains(x))
            fail(*k, cat("@stores names '", x, "', which is no parameter of '",
                         k->text, "'"));
      for (const auto &[symbol, sig] : sigs_)
        if (sig.item && sig.item->text == k->text && !sig.isGeneric())
          for (size_t i : notKept)
            hold(sig, i, *k, k->text, !says);
    }
  }
}

// Whether a call of `at.first` keeps the argument for its parameter
// `at.second`: no answer where a function that it may reach comes later.
std::optional<Gen::Keeps> Gen::keeps(const Argument &at) {
  if (auto known = knownKept_.find(at); known != knownKept_.end())
    return known->second;
  bool all = true;
  Keeps out;
  std::set<Argument> seen{at};
  std::vector<Argument> work{at};
  while (!work.empty()) {
    Argument next = work.back();
    work.pop_back();
    auto had = stored_.find(next);
    if (had == stored_.end()) {
      auto sig = sigs_.find(next.first);
      if (sig == sigs_.end() || next.second >= sig->second.params.size())
        return Keeps{true, {}};
      auto fn = module_.lookupSymbol<mlir::func::FuncOp>(next.first);
      Stored does;
      // One with no body here says it by a mark.
      if (fn && elsewhere(fn)) {
        does = saidOf(sig->second, sig->second.params[next.second]);
      } else if (!fn || fn.getBody().back().empty() ||
                 !mlir::isa<mlir::func::ReturnOp>(fn.getBody().back().back())) {
        // Nor has the function being generated a `return` yet.
        all = false;
        continue;
      } else if (fn.getNumArguments() != sig->second.params.size()) {
        does.kept = true;
      } else {
        does = storedBy(fn, sig->second, next.second);
      }
      had = stored_.emplace(next, std::move(does)).first;
    }
    if (had->second.kept)
      return Keeps{true, {}};
    if (had->second.derived)
      out.by.insert(next);
    for (const Argument &to : had->second.through)
      if (seen.insert(to).second)
        work.push_back(to);
  }
  if (!all)
    return std::nullopt;
  return out;
}

// Once every function is generated: what the calls that were left open keep.
std::map<Gen::Argument, Gen::Keeps> Gen::settleKept() {
  std::map<Argument, Keeps> out;
  for (const Argument &at : std::exchange(openKept_, {}))
    out[at] = keeps(at).value_or(Keeps{true, {}});
  return out;
}

} // namespace pia::irgen
