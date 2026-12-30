#include "Needless.h"

#include <algorithm>
#include <iostream>
#include <map>
#include <set>
#include <vector>

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringRef.h"

#include "dialect/PiaDialect.h"
#include "sema/State.h"
#include "support/Cat.h"
#include "syntax/Diagnostics.h"
#include "syntax/Interfaces.h"
#include "syntax/Lint.h"
#include "verify/Varying.h"

namespace pia::piac {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

const Node *functionAt(const Node &tree, uint32_t at) {
  const Node *in = nullptr;
  for (const NodePtr &item : tree.kids)
    if (item->kind == NodeKind::LetItem &&
        item->flags.find("import") == std::string::npos &&
        item->loc.offset <= at && (!in || in->loc.offset <= item->loc.offset))
      in = item.get();
  return in;
}

void warnNeedlessAsserts(const Asserted &asserted, const Node &tree,
                         const std::string &file, std::string_view source) {
  for (const auto &[at, a] : asserted) {
    const Node *in = functionAt(tree, at);
    if (!a.needless || !in || syntax::allowsLint(*in, "needless_assert"))
      continue;
    syntax::Lint l;
    l.name = "needless_assert";
    l.loc = a.at;
    l.message = cat("nothing in '", in->text, "' may have given ",
                    a.name.empty() ? "this" : cat("'", a.name, "'"),
                    " to another holder", a.readable ? " to write" : "",
                    ", which piac sees without this assertion; leave it out");
    syntax::printLint(std::cerr, l, file, source);
  }
}

namespace {

bool isLoan(const Node &n) {
  return n.kind == NodeKind::Apply && n.kids.size() == 3 &&
         n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "unsafe" &&
         n.kids[1]->kind == NodeKind::Name && n.kids[1]->text == "loan";
}

// Puts `assert writable b; b` for each `unsafe loan b` under `n`, and lists
// where they stood.
void replaceLoans(NodePtr &n, std::vector<syntax::SourceLoc> &loans) {
  for (NodePtr &k : n->kids)
    if (k)
      replaceLoans(k, loans);
  if (!isLoan(*n))
    return;
  syntax::SourceLoc at = n->loc;
  loans.push_back(at);
  NodePtr b = std::move(n->kids[2]);
  NodePtr asked = syntax::makeNode(NodeKind::Apply, at);
  asked->add(syntax::makeNode(NodeKind::Name, at, "writable"));
  asked->add(syntax::clone(*b));
  NodePtr seq = syntax::makeNode(NodeKind::Sequence, at);
  seq->add(syntax::makeNode(NodeKind::Assert, at))->add(std::move(asked));
  seq->add(std::move(b));
  n = std::move(seq);
}

} // namespace

void warnNeedlessLoans(const Node &tree, const std::string &file,
                       std::string_view source, mlir::MLIRContext &ctx,
                       const irgen::Options &irgenOptions,
                       const verify::Options &verifyOptions) {
  // The functions that may do without theirs, by where they start.
  std::set<uint32_t> left;
  for (const NodePtr &item : tree.kids)
    if (functionAt(tree, item->loc.offset) == item.get() &&
        !syntax::allowsLint(*item, "needless_loan"))
      syntax::preorder(*item, [&](const Node &n) {
        if (isLoan(n))
          left.insert(item->loc.offset);
        return true;
      });
  auto startOf = [&](uint32_t at) {
    const Node *in = functionAt(tree, at);
    return in ? in->loc.offset : 0;
  };
  // Each round leaves out the functions that need theirs.
  mlir::OwningOpRef<mlir::ModuleOp> module;
  std::vector<syntax::SourceLoc> loans;
  Asserted asserted;
  while (!left.empty() && !module) {
    NodePtr without = syntax::clone(tree);
    loans.clear();
    asserted.clear();
    for (size_t i = 0; i < tree.kids.size(); ++i)
      if (functionAt(tree, tree.kids[i]->loc.offset) == tree.kids[i].get() &&
          left.contains(tree.kids[i]->loc.offset))
        replaceLoans(without->kids[i], loans);
    irgen::Options options = irgenOptions;
    options.explainLine = 0;
    options.explanations = nullptr;
    options.resolvedEmbeds = nullptr;
    options.relied = nullptr;
    options.asserted = &asserted;
    syntax::Diagnostics diags;
    module = irgen::generate(*without, file, ctx, diags, options);
    size_t before = left.size();
    if (diags.hasErrors()) {
      module = nullptr;
      for (const syntax::Diagnostic &d : diags.errors())
        left.erase(startOf(d.loc.offset));
    } else {
      // What a loan is of may be someone else's.
      for (const syntax::SourceLoc &at : loans)
        if (auto a = asserted.find(at.offset);
            a == asserted.end() || !a->second.fresh)
          left.erase(startOf(at.offset));
      if (left.size() != before)
        module = nullptr;
    }
    if (!module && left.size() == before)
      return;
  }
  if (left.empty())
    return;

  verify::Options options = verifyOptions;
  options.only.clear();
  options.coreFile.clear();
  options.goalsDir.clear();
  options.manifestsDir.clear();
  options.checkVacuity = false;
  for (uint32_t at : left)
    options.only.push_back(functionAt(tree, at)->text);
  if (mlir::failed(verify::resolveOverloads(*module, options)))
    return;
  // A goal that is not proved keeps the loans of the function it is in.
  verify::Stats stats;
  for (const verify::Outcome &o :
       verify::verifyModule(*module, options, &stats)) {
    if (o.status == verify::Status::Proved)
      continue;
    // file:line:col
    unsigned line = 0;
    llvm::StringRef(o.where).rsplit(':').first.rsplit(':').second.getAsInteger(
        10, line);
    const Node *in = nullptr;
    for (const NodePtr &item : tree.kids)
      if (functionAt(tree, item->loc.offset) == item.get() &&
          item->loc.line <= line && (!in || in->loc.offset <= item->loc.offset))
        in = item.get();
    if (in)
      left.erase(in->loc.offset);
  }
  std::sort(loans.begin(), loans.end(),
            [](const auto &a, const auto &b) { return a.offset < b.offset; });
  for (const syntax::SourceLoc &at : loans) {
    if (!left.contains(startOf(at.offset)))
      continue;
    const irgen::Options::Asserted &a = asserted.at(at.offset);
    std::string b = a.name.empty() ? "the buffer" : cat("'", a.name, "'");
    syntax::Lint l;
    l.name = "needless_loan";
    l.loc = at;
    l.message = cat("'", functionAt(tree, at.offset)->text,
                    "' proves without this 'unsafe loan', since nothing else "
                    "may hold ",
                    b, " here; use ", b, " itself");
    if (!a.needless)
      l.message +=
          cat(", after 'assert writable ", a.name.empty() ? "b" : a.name, "'");
    syntax::printLint(std::cerr, l, file, source);
  }
}

void warnHazards(mlir::ModuleOp module, const std::string &file,
                 std::string_view source) {
  // One view may stand in several instances of a generic function.
  std::map<std::pair<unsigned, unsigned>, bool> found;
  module.walk([&](ViewOp v) {
    auto asks = v->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.asks");
    if (!asks || v->hasAttr("pia.accepted"))
      return;
    auto at = v.getLoc()->findInstanceOf<mlir::FileLineColLoc>();
    if (at && at.getFilename().getValue() == file)
      found[{at.getLine(), at.getColumn()}] |= asks[1] > 1;
  });
  for (const auto &[at, aligned] : found) {
    syntax::Lint l;
    l.name = "unsafe_hazard";
    l.loc.line = at.first;
    l.loc.column = at.second;
    size_t offset = 0;
    for (unsigned line = 1; line < at.first; ++line)
      offset = source.find('\n', offset) + 1;
    l.loc.offset = static_cast<uint32_t>(offset + at.second - 1);
    l.message = cat(
        "nothing says that this memory is there",
        aligned ? ", that its address is aligned" : "",
        " or that it is lent to this function; say so with 'unsafe lent at n' "
        "in a 'requires', or in an 'assume' before the view, or accept it with "
        "'@allow(unsafe_hazard)' in front of the view");
    syntax::printLint(std::cerr, l, file, source);
  }
}

namespace {

// A call that may do nothing: `drain ()`, whose postcondition says what the
// states it changes are after it, whatever they were.
struct Call {
  syntax::SourceLoc at;
  uint32_t in = 0; // where the function it is in starts
  std::string callee;
  std::vector<std::string> states; // those it may change
};

bool names(const Node &n, llvm::StringRef name) {
  bool found = false;
  syntax::preorder(n, [&](const Node &k) {
    found |= k.kind == NodeKind::Name && k.text == name;
    return !found;
  });
  return found;
}

// `s.[0]`, the value of a state.
bool isValueOf(const Node &n, const std::vector<std::string> &states) {
  return n.kind == NodeKind::Index && n.kids[0]->kind == NodeKind::Name &&
         llvm::is_contained(states, n.kids[0]->text);
}

// Whether `clause` says what one of `states` is, without `old`: `s = e`,
// `count s = 0`, or `s` of a bool. An operator is a call of the prelude's
// function by now.
bool fixes(const Node &clause, const std::vector<std::string> &states) {
  auto applies = [&](llvm::StringRef op) {
    return clause.kind == NodeKind::Apply && clause.kids.size() == 3 &&
           clause.kids[0]->kind == NodeKind::Name &&
           clause.kids[0]->text == op && clause.kids[0]->flags == "prelude";
  };
  if (applies("and"))
    return fixes(*clause.kids[1], states) || fixes(*clause.kids[2], states);
  if (names(clause, "old") || names(clause, "result"))
    return false;
  return isValueOf(clause, states) ||
         (applies("eq") && llvm::any_of(states, [&](const std::string &s) {
            return names(clause, s);
          }));
}

// The functions of `module` that do something besides changing states: they
// call C or code that piac does not see, or change atomic cells, themselves or
// through what they call.
std::set<std::string> actOutside(mlir::ModuleOp module) {
  std::set<std::string> out;
  std::map<std::string, std::set<std::string>> callees;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    const std::string name = f.getSymName().str();
    if (f->hasAttr("pia.impure") || f->hasAttr("pia.reenters") ||
        f->hasAttr("pia.blocking") || f->hasAttr("pia.extern"))
      out.insert(name);
    f.walk([&](mlir::Operation *op) {
      if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op))
        callees[name].insert(c.getCallee().str());
      else if (verify::mayVary(op) && !mlir::isa<StateOp>(op))
        out.insert(name);
    });
  }
  for (bool more = true; more;) {
    more = false;
    for (const auto &[f, calls] : callees)
      if (!out.contains(f) && llvm::any_of(calls, [&](const std::string &c) {
            return out.contains(c);
          }))
        more = out.insert(f).second;
  }
  return out;
}

// The functions whose calls may do nothing, each with the states it may change.
std::map<std::string, std::vector<std::string>>
mayDoNothing(const Node &tree, mlir::ModuleOp module,
             const sema::ModuleState &state,
             const irgen::Options::StaticFootprints *footprints) {
  std::map<std::string, std::vector<std::string>> out;
  std::map<std::string, int> defined;
  for (const NodePtr &item : tree.kids)
    if (item->kind == NodeKind::LetItem)
      ++defined[item->text];
  std::set<std::string> outside;
  bool looked = false;
  for (const NodePtr &item : tree.kids) {
    if (item->kind != NodeKind::LetItem || item->kids.size() < 4 ||
        defined[item->text] > 1)
      continue;
    std::vector<std::string> states = sema::statesTaken(*item);
    const Node &annot = *item->kids[1]->kids[0];
    if (states.empty() || annot.kids.size() < 2 ||
        annot.kids[1]->text != "unit" ||
        llvm::any_of(item->kids[0]->kids, [](const NodePtr &p) {
          if (p->kids.empty())
            return false;
          llvm::StringRef mods =
              p->kids[0]->kids.empty()
                  ? llvm::StringRef()
                  : llvm::StringRef(p->kids[0]->kids[0]->text);
          return mods.contains("out") || mods.contains("moved");
        }))
      continue;
    // One that the function leaves alone has a frame that says so.
    std::vector<const Node *> clauses;
    for (const NodePtr &c : item->kids[2]->kids) {
      if (c->kind != NodeKind::Ensures)
        continue;
      const Node &said = *c->kids[0];
      if (said.flags == "state_frame")
        llvm::erase(states, said.kids[0]->kids[0]->text);
      else if (c->flags != sema::kStateClauseFlag)
        clauses.push_back(&said);
    }
    if (footprints)
      for (const auto &[symbol, keys] : footprints->assigned)
        if (symbol.substr(0, symbol.find_first_of("(<#")) == item->text)
          for (const std::string &key : keys)
            if (!llvm::is_contained(states, key))
              states.push_back(key);
    if (states.empty() || llvm::none_of(clauses, [&](const Node *c) {
          return fixes(*c, states);
        }))
      continue;
    // A static has no one type to compare, and another thread may change a
    // state that has a lock before the call takes it.
    if (llvm::any_of(states, [&](const std::string &s) {
          auto d = state.states.find(s);
          return d == state.states.end() || d->second->locked;
        }))
      continue;
    if (!looked)
      outside = actOutside(module);
    looked = true;
    if (llvm::none_of(outside, [&](const std::string &symbol) {
          return symbol.substr(0, symbol.find_first_of("(<#")) == item->text;
        }))
      out.emplace(item->text, std::move(states));
  }
  return out;
}

// Puts `let was = s in (f x; assert s = was)` for each such call
// `f x` under `n`, and lists the calls. `only` picks some, by their places.
void askCalls(NodePtr &n, uint32_t in,
              const std::map<std::string, std::vector<std::string>> &callees,
              const std::set<uint32_t> *only, std::vector<Call> &calls) {
  if (n->kind == NodeKind::Quote || n->kind == NodeKind::Contracts)
    return;
  for (NodePtr &k : n->kids)
    if (k)
      askCalls(k, in, callees, only, calls);
  if (n->kind != NodeKind::Apply || n->kids[0]->kind != NodeKind::Name)
    return;
  auto f = callees.find(n->kids[0]->text);
  const syntax::SourceLoc at = n->loc;
  if (f == callees.end() || (only && !only->contains(at.offset)))
    return;
  calls.push_back({at, in, f->first, f->second});
  auto name = [&](const std::string &text) {
    return syntax::makeNode(NodeKind::Name, at, text);
  };
  auto value = [&](const std::string &s) {
    NodePtr i = syntax::makeNode(NodeKind::Index, at);
    i->add(name(s));
    i->add(syntax::makeNode(NodeKind::IntLit, at, "0"));
    return i;
  };
  auto was = [&](size_t i) { return cat("__pia_was_", at.offset, "_", i); };
  NodePtr same;
  for (size_t i = 0; i < f->second.size(); ++i) {
    NodePtr eq = syntax::makeNode(NodeKind::Binary, at, "=");
    eq->add(value(f->second[i]));
    eq->add(name(was(i)));
    if (same) {
      NodePtr both = syntax::makeNode(NodeKind::Binary, at, "&&");
      both->add(std::move(same));
      both->add(std::move(eq));
      same = std::move(both);
    } else {
      same = std::move(eq);
    }
  }
  NodePtr body = syntax::makeNode(NodeKind::Sequence, at);
  body->add(std::move(n));
  Node *ask = body->add(syntax::makeNode(NodeKind::Assert, at));
  ask->flags = sema::kStateBefore;
  ask->add(std::move(same));
  for (size_t i = f->second.size(); i-- > 0;) {
    NodePtr let = syntax::makeNode(NodeKind::LetIn, at, was(i));
    let->flags = sema::kStateBefore;
    let->add(syntax::makeNode(NodeKind::Params, at));
    let->add(syntax::makeNode(NodeKind::None, at));
    let->add(syntax::makeNode(NodeKind::Contracts, at));
    let->add(value(f->second[i]));
    let->add(std::move(body));
    body = std::move(let);
  }
  n = std::move(body);
}

// What such a goal may cost: a call that takes longer to judge is not one that
// a reader sees through either.
constexpr unsigned kRedundantCallLimit = 2'000'000;

} // namespace

void warnRedundantCalls(const Node &tree, mlir::ModuleOp proved,
                        const sema::ModuleState &state, const std::string &file,
                        std::string_view source, mlir::MLIRContext &ctx,
                        const irgen::Options &irgenOptions,
                        const verify::Options &verifyOptions) {
  if (state.states.empty())
    return;
  const std::map<std::string, std::vector<std::string>> callees =
      mayDoNothing(tree, proved, state, irgenOptions.footprints);
  if (callees.empty())
    return;
  std::vector<Call> calls;
  std::set<uint32_t> asked;
  mlir::OwningOpRef<mlir::ModuleOp> module;
  // Each round leaves out the calls whose states have no equality to ask for.
  for (bool first = true; !module; first = false) {
    NodePtr with = syntax::clone(tree);
    calls.clear();
    for (size_t i = 0; i < tree.kids.size(); ++i) {
      const Node &item = *tree.kids[i];
      if (functionAt(tree, item.loc.offset) == &item && item.kids.size() > 3 &&
          item.flags.find("from:") == std::string::npos &&
          item.flags.find("state_entry:") == std::string::npos &&
          !syntax::allowsLint(item, "redundant_call"))
        askCalls(with->kids[i]->kids[3], item.loc.offset, callees,
                 first ? nullptr : &asked, calls);
    }
    if (calls.empty())
      return;
    asked.clear();
    for (const Call &c : calls)
      asked.insert(c.at.offset);
    irgen::Options options = irgenOptions;
    options.explainLine = 0;
    options.explanations = nullptr;
    options.resolvedEmbeds = nullptr;
    options.relied = nullptr;
    options.asserted = nullptr;
    syntax::Diagnostics diags;
    module = irgen::generate(*with, file, ctx, diags, options);
    for (auto &d : diags.errors())
      std::cerr << "DBG " << d.loc.line << " " << d.message << "\n";
    if (!diags.hasErrors())
      break;
    module = nullptr;
    const size_t before = asked.size();
    for (const syntax::Diagnostic &d : diags.errors())
      asked.erase(d.loc.offset);
    if (asked.size() == before)
      return;
  }
  if (!module)
    return;

  verify::Options options = verifyOptions;
  options.only.clear();
  options.coreFile.clear();
  options.goalsDir.clear();
  options.manifestsDir.clear();
  options.checkVacuity = false;
  options.rlimit = options.rlimit
                       ? std::min(options.rlimit, kRedundantCallLimit)
                       : kRedundantCallLimit;
  auto placeOf = [&](const Call &c) {
    return cat(file, ":", c.at.line, ":", c.at.column);
  };
  for (const Call &c : calls)
    options.only.push_back(placeOf(c));
  if (mlir::failed(verify::resolveOverloads(*module, options)))
    return;
  // A call in a generic function is asked about at each instance.
  std::map<std::string, bool> nothing;
  verify::Stats stats;
  for (const verify::Outcome &o :
       verify::verifyModule(*module, options, &stats))
    if (o.kind == contract::ObligationKind::assert_) {
      auto at = nothing.try_emplace(o.where, true).first;
      at->second &= o.status == verify::Status::Proved;
    }
  std::sort(calls.begin(), calls.end(), [](const Call &a, const Call &b) {
    return a.at.offset < b.at.offset;
  });
  for (const Call &c : calls) {
    auto at = nothing.find(placeOf(c));
    if (at == nothing.end() || !at->second)
      continue;
    std::string states;
    for (size_t i = 0; i < c.states.size(); ++i)
      states += cat(i == 0                     ? ""
                    : i + 1 == c.states.size() ? " and "
                                               : ", ",
                    "'", c.states[i], "'");
    syntax::Lint l;
    l.name = "redundant_call";
    l.loc = c.at;
    l.message = cat("this call of '", sema::behindWrapper(c.callee),
                    "' changes nothing: ", states,
                    c.states.size() == 1 ? " is" : " are",
                    " proved to be the same after it as before; leave it out");
    syntax::printLint(std::cerr, l, file, source);
  }
}

} // namespace pia::piac
