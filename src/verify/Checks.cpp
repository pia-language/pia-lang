#include "verify/Checks.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <climits>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <thread>
#include <utility>

#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/SMT/IR/SMTDialect.h"
#include "mlir/Dialect/SMT/IR/SMTOps.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/Matchers.h"
#include "pia-solve/Signature.h"
#include "support/Cat.h"
#include "transforms/ScalarizeRecords.h"
#include "verify/Accesses.h"
#include "verify/Jobs.h"
#include "verify/Presburger.h"
#include "verify/Solve.h"
#include "verify/Workers.h"
#include "z3++.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/ADT/SmallVector.h"

namespace pia::verify {

using contract::ObligationKind;
using mlir::Operation;
using solve::cacheLookup;
using solve::cacheStore;
using solve::canIntBlast;
using solve::coreAxioms;
using solve::goalHash;
using solve::kTheoryCheckRlimit;
using solve::kTrackedTimeoutMs;
using solve::rlimitCount;
using solve::scriptOf;
using solve::SolverCost;
using solve::solverCost;
using solve::tracked;

// What a box's direct overload may cost to prove: a call it cannot be is
// most often refuted at once, and one that needs more than this is left
// to the descriptor, which is correct either way.
constexpr unsigned kBoxDirectBudget = 2'000'000;

mlir::LogicalResult resolveOverloads(mlir::ModuleOp module,
                                     const Options &options,
                                     std::vector<Dispatch> *dispatch) {
  struct Site {
    std::string fn;
    unsigned index; // among the function's calls, in walk order
    mlir::func::CallOp call;
    std::vector<std::string> candidates;
  };
  std::vector<Site> sites;
  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    unsigned i = 0;
    fn.walk([&](mlir::func::CallOp c) {
      if (auto a =
              c->getAttrOfType<mlir::ArrayAttr>("pia.overload_candidates")) {
        Site s{fn.getSymName().str(), i, c, {}};
        for (auto ref : a.getAsRange<mlir::FlatSymbolRefAttr>())
          s.candidates.push_back(ref.getValue().str());
        sites.push_back(std::move(s));
      }
      ++i;
    });
  }
  if (sites.empty())
    return mlir::success();
  module.getContext()->loadDialect<mlir::smt::SMTDialect>();
  // Encoding needs a module without records; the choices are copied back.
  mlir::OwningOpRef<mlir::ModuleOp> copy = module.clone();
  if (mlir::failed(transforms::scalarizeRecords(*copy)))
    return mlir::failure();
  Options o = options;
  o.only.clear();
  for (Site &s : sites) {
    auto fn = copy->lookupSymbol<mlir::func::FuncOp>(s.fn);
    if (!fn)
      return mlir::failure();
    mlir::func::CallOp target;
    unsigned i = 0;
    fn.walk([&](mlir::func::CallOp c) {
      if (i++ == s.index)
        target = c;
    });
    if (!target)
      return mlir::failure();
    unsigned width = encodingWidth(*copy, fn);
    std::string chosen;
    bool boxDirect = false;
    for (size_t k = 0; k + 1 < s.candidates.size() && chosen.empty(); ++k) {
      target.setCallee(s.candidates[k]);
      // The choice changes the call graph, so which functions run on the
      // device.
      ModuleScan scan(*copy);
      auto callee = copy->lookupSymbol<mlir::func::FuncOp>(s.candidates[k]);
      bool direct = callee && callee->hasAttr("pia.box_direct");
      boxDirect |= direct;
      Options budget = o;
      if (direct)
        budget.rlimit =
            o.rlimit ? std::min(o.rlimit, kBoxDirectBudget) : kBoxDirectBudget;
      std::vector<Goal> goals;
      buildQuery(*copy, scan, fn, width, -1, goals);
      bool all = true;
      for (size_t g = 0; g < goals.size() && all; ++g) {
        if (goals[g].op != target.getOperation() ||
            goals[g].kind != ObligationKind::requires_)
          continue;
        if (goals[g].byIntervals)
          continue;
        if (goals[g].skipped) {
          all = false;
          continue;
        }
        std::vector<Goal> unused;
        Job job{0,
                buildQuery(*copy, scan, fn, width, static_cast<int>(g), unused),
                width, ""};
        job.script = scriptOf(job.query.smtlib);
        job.encoded = !job.query.smtlib.empty() && job.query.reached;
        job.strategy = strategyOf(fn);
        Outcome out;
        solve::Stats js;
        // The cache is read, not written: this query can be the goal's
        // own, which the Presburger stage may decide at no cost (#1144).
        solve::Options so = solveOptions(budget);
        so.cacheWrites = false;
        solveJob(job, so, out, js, /*staged=*/false);
        all = out.status == Status::Proved;
      }
      if (all)
        chosen = s.candidates[k];
    }
    if (chosen.empty()) {
      chosen = s.candidates.back();
      auto caller = module.lookupSymbol<mlir::func::FuncOp>(s.fn);
      auto allow = caller ? caller->getAttrOfType<mlir::ArrayAttr>("pia.allow")
                          : nullptr;
      bool allowed = false;
      if (allow)
        for (auto a : allow.getAsRange<mlir::StringAttr>())
          allowed |= a.getValue() == "box_dispatch";
      if (boxDirect && dispatch && !allowed)
        dispatch->push_back({formatLoc(s.call.getLoc()), s.fn,
                             llvm::StringRef(chosen).split('(').first.str()});
    }
    target.setCallee(chosen);
    target->removeAttr("pia.overload_candidates");
    s.call.setCallee(chosen);
    s.call->removeAttr("pia.overload_candidates");
  }
  return mlir::success();
}

// What a probe may spend. An arm that cannot run is usually shown so
// quickly; one that can may take a long search for a model, which is not
// worth having, so `unknown` within the budget leaves the arm as it is.
constexpr unsigned kProbeBudget = 20'000;

// Whether a probe's query rests only on what the module proves: no
// `assume`, no theory axiom, and no contract of an extern, of an import
// its module takes on trust or of a lowering not proved (#685, #807).
static bool restsOnProofs(mlir::ModuleOp module, const Query &q) {
  if (q.smtlib.empty() || !q.reached || !q.assumes.empty() || !q.axioms.empty())
    return false;
  for (const std::string &c : q.contracts) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(c);
    if (!f || f->hasAttr("pia.extern") || f->hasAttr("pia.trusted_contract") ||
        (f->hasAttr("pia.lower") && !f->hasAttr("pia.lower_proved")))
      return false;
  }
  return true;
}

void probeArms(mlir::ModuleOp module, const std::vector<Probe> &probes,
               const Options &options, Stats &st) {
  if (probes.empty())
    return;
  const ModuleScan scan(module);
  // Whether each probe was asked, showed its arm cannot run, and its cost.
  struct Result {
    bool asked = false;
    bool dead = false;
    unsigned long long cost = 0;
    std::vector<std::string> contracts; // those its query assumed
  };
  std::vector<Result> results(probes.size());
  auto probe = [&](const Probe &pr, Result &res) {
    std::vector<Goal> unused;
    Query q = buildQuery(module, scan, pr.fn, pr.width,
                         static_cast<int>(pr.goal), unused);
    if (!restsOnProofs(module, q))
      return;
    res.contracts = q.contracts;
    res.asked = true;
    z3::context ctx;
    z3::params p(ctx);
    p.set("timeout", options.timeoutMs);
    unsigned budget = kProbeBudget;
    if (options.rlimit)
      budget = std::min(budget, options.rlimit);
    p.set("rlimit", budget);
    z3::solver s(ctx);
    s.set(p);
    try {
      s.from_string(scriptOf(q.smtlib).c_str());
      unsigned long long before = rlimitCount(s);
      z3::check_result r = s.check();
      res.cost = rlimitCount(s) - before;
      res.dead = r == z3::unsat;
    } catch (const z3::exception &) {
    }
  };
  unsigned threads = options.jobs
                         ? options.jobs
                         : std::max(1u, std::thread::hardware_concurrency());
  // The MLIR context's uniquers lock only when it is multi-threaded.
  if (!module.getContext()->isMultithreadingEnabled())
    threads = 1;
  threads = std::min<size_t>(threads, probes.size());
  if (threads > 1)
    module->walk([](mlir::Block *block) { block->recomputeOpOrder(); });
  std::atomic<size_t> next{0};
  auto worker = [&] {
    Budget::Guard guard(options.budget);
    for (size_t k; (k = next.fetch_add(1)) < probes.size();)
      if (!options.budget || !options.budget->stopped())
        probe(probes[k], results[k]);
  };
  runWorkers(threads, options.onCallingThread, worker);
  llvm::DenseMap<Operation *, llvm::SmallVector<int64_t, 2>> dead;
  llvm::DenseMap<Operation *, llvm::SetVector<mlir::Attribute>> on;
  for (size_t k = 0; k < probes.size(); ++k) {
    const Result &res = results[k];
    st.probes += res.asked;
    st.probeCost += res.cost;
    if (!res.dead)
      continue;
    ++st.deadArms;
    dead[probes[k].op].push_back(probes[k].arm);
    for (const std::string &c : res.contracts)
      on[probes[k].op].insert(mlir::StringAttr::get(module.getContext(), c));
  }
  // The contracts of this module among them may yet turn out to rest on a
  // trusted item (classifyTrust).
  for (auto &[op, contracts] : on)
    op->setAttr(
        "pia.dead_arms_on",
        mlir::ArrayAttr::get(module.getContext(), contracts.getArrayRef()));
  for (auto &[op, arms] : dead)
    op->setAttr("pia.dead_arms",
                mlir::DenseI64ArrayAttr::get(module.getContext(), arms));
}

void onThreads(mlir::ModuleOp module, const Options &options, size_t n,
               llvm::function_ref<void(size_t)> work) {
  unsigned threads = options.jobs
                         ? options.jobs
                         : std::max(1u, std::thread::hardware_concurrency());
  // The MLIR context's uniquers lock only when it is multi-threaded.
  if (!module.getContext()->isMultithreadingEnabled())
    threads = 1;
  threads = std::min<size_t>(threads, n);
  if (threads > 1)
    module->walk([](mlir::Block *block) { block->recomputeOpOrder(); });
  std::atomic<size_t> next{0};
  auto worker = [&] {
    Budget::Guard guard(options.budget);
    for (size_t k; (k = next.fetch_add(1)) < n;)
      if (!options.budget || !options.budget->stopped())
        work(k);
  };
  runWorkers(threads, options.onCallingThread, worker);
}

// Solves the access probes (#807, verify/Accesses.h): for each pair of
// accesses of one buffer, whether any iteration of one can touch the
// element any iteration of the other touches. A probe holds when every
// goal of its function is proved, by the Presburger stage and then Z3 on
// a probe's budget, from the function's `requires` and the loops' bounds
// alone, with nothing trusted. Each pair that holds is listed on its
// function as `pia.disjoint`, with the probe's goal ids, for codegen's
// `disjoint` fact; the probe functions are then erased. Like the arm
// probes, these are asked only by a build that optimises, and are not
// outcomes: one that fails costs a fact, never an error.
// What each goal of an access probe may spend in Z3. Disjoint rows of a
// matrix, `i * n + j` against `k * n + j` with `k < i`, cost about 70,000
// by int-blasting; an overlap that is real can spend it all, at most once
// per goal and 16 probes per function (raiseAccessProbes).
constexpr unsigned kAccessProbeBudget = 200'000;

std::vector<Wrong> probeHazards(mlir::ModuleOp module,
                                const std::vector<Probe> &probes,
                                const Options &options, Stats &st) {
  std::vector<Wrong> wrong;
  if (probes.empty())
    return wrong;
  const ModuleScan scan(module);
  // The questions of one view stand side by side, kHazard first.
  std::vector<size_t> views;
  for (size_t k = 0; k < probes.size(); ++k)
    if (probes[k].arm == kHazard)
      views.push_back(k);
  struct Result {
    std::string claim;
    unsigned asked = 0;
    unsigned long long cost = 0;
  };
  std::vector<Result> results(views.size());
  onThreads(module, options, views.size(), [&](size_t v) {
    Result &res = results[v];
    auto holds = [&](int which) {
      const Probe &pr = probes[views[v] + (which - kHazard)];
      std::vector<Goal> unused;
      Query q = buildQuery(module, scan, pr.fn, pr.width,
                           static_cast<int>(pr.goal), unused);
      if (q.smtlib.empty() || !q.reached)
        return false;
      ++res.asked;
      z3::context ctx;
      z3::params p(ctx);
      p.set("timeout", options.timeoutMs);
      p.set("rlimit", options.rlimit ? std::min(kProbeBudget, options.rlimit)
                                     : kProbeBudget);
      z3::solver s(ctx);
      s.set(p);
      try {
        s.from_string(scriptOf(q.smtlib).c_str());
        unsigned long long before = rlimitCount(s);
        bool none = s.check() == z3::unsat;
        res.cost += rlimitCount(s) - before;
        return none;
      } catch (const z3::exception &) {
        return false;
      }
    };
    if (!holds(kHazard) || holds(kUnreached))
      return;
    res.claim = holds(kNull) ? "the view is at an address other than 0"
                : holds(kUnaligned)
                    ? "the view's address is aligned for its elements"
                    : "the view ends before the last address does";
  });
  for (size_t v = 0; v < views.size(); ++v) {
    st.probes += results[v].asked;
    st.probeCost += results[v].cost;
    if (results[v].claim.empty())
      continue;
    Probe pr = probes[views[v]];
    Outcome out;
    out.status = Status::Failed;
    out.kind = contract::ObligationKind::assert_;
    out.where = formatLoc(pr.op->getLoc());
    out.function = pr.fn.getSymName().str();
    out.claim = results[v].claim;
    out.method = "it never is";
    out.hint = "this view is wrong on every run that gets to it";
    wrong.push_back({pr.op, std::move(out)});
  }
  return wrong;
}

void probeAccesses(mlir::ModuleOp module, const Options &options, Stats &st) {
  std::vector<AccessProbe> probes = raiseAccessProbes(module);
  if (probes.empty())
    return;
  // After the probes are made: they are functions of the module.
  const ModuleScan scan(module);
  mlir::SymbolTable symbols(module);
  std::vector<unsigned> widths;
  widths.reserve(probes.size());
  for (const AccessProbe &p : probes)
    widths.push_back(encodingWidth(module, p.probe, &symbols));
  struct Result {
    bool proved = false;
    size_t goals = 0;
    bool smt = false;
    unsigned long long cost = 0;
  };
  std::vector<Result> results(probes.size());
  onThreads(module, options, probes.size(), [&](size_t k) {
    const AccessProbe &p = probes[k];
    Result &res = results[k];
    std::vector<Goal> goals;
    buildQuery(module, scan, p.probe, widths[k], -1, goals);
    if (goals.empty())
      return;
    for (const Goal &g : goals)
      if (g.skipped || g.probeArm >= 0)
        return;
    for (size_t i = 0; i < goals.size(); ++i) {
      if (goals[i].byIntervals)
        continue;
      std::vector<Goal> unused;
      Query q =
          buildQuery(module, scan, p.probe, widths[k], static_cast<int>(i),
                     unused, false, false, options.presburger);
      if (!restsOnProofs(module, q))
        return;
      bool proved = q.fpl.kind == presburger::Result::Kind::Proved ||
                    (q.fplProblem && presburger::solve(*q.fplProblem).kind ==
                                         presburger::Result::Kind::Proved);
      // An index is often a product of a loop variable and a parameter,
      // `i * n + j`, so a quantifier-free probe goes to Z3's int-blasting
      // solver (ADR 0066), as a goal does, before the bit-blaster.
      std::string script = scriptOf(q.smtlib);
      bool blast = options.intBlast && canIntBlast(script);
      unsigned long long spent = 0;
      for (int attempt = blast ? 0 : 1; !proved && attempt < 2; ++attempt) {
        z3::context ctx;
        z3::params prm(ctx);
        prm.set("timeout", options.timeoutMs);
        // The two attempts share one budget, so a probe that neither
        // decides costs no more than one that one of them does.
        unsigned long long left =
            kAccessProbeBudget -
            std::min<unsigned long long>(spent, kAccessProbeBudget);
        if (left < 1000)
          break;
        unsigned budget = static_cast<unsigned>(left);
        if (options.rlimit)
          budget = std::min(budget, options.rlimit);
        prm.set("rlimit", budget);
        z3::solver s =
            attempt == 0
                ? (z3::tactic(ctx, "ackermannize_bv") & z3::tactic(ctx, "smt"))
                      .mk_solver()
                : z3::solver(ctx);
        if (attempt == 0)
          prm.set("smt.bv.solver", 2u);
        s.set(prm);
        try {
          s.from_string(
              (attempt == 0 ? solve::shiftsAsProducts(script) : script)
                  .c_str());
          unsigned long long before = rlimitCount(s);
          z3::check_result r = s.check();
          res.cost += rlimitCount(s) - before;
          res.smt = true;
          proved = r == z3::unsat;
          spent += rlimitCount(s) - before;
          // A model from int-blasting is a real overlap, since the
          // translation is exact: the bit-blaster would find it again.
          if (r == z3::sat)
            break;
        } catch (const z3::exception &) {
        }
      }
      if (!proved)
        return;
    }
    res.goals = goals.size();
    res.proved = true;
  });
  mlir::Builder b(module.getContext());
  auto append = [&](mlir::func::FuncOp fn, llvm::StringRef name,
                    mlir::Attribute entry) {
    llvm::SmallVector<mlir::Attribute> list;
    if (auto old = fn->getAttrOfType<mlir::ArrayAttr>(name))
      list.append(old.begin(), old.end());
    list.push_back(entry);
    fn->setAttr(name, b.getArrayAttr(list));
  };
  auto idsOf = [&](AccessProbe &p, const Result &res,
                   llvm::SmallVectorImpl<mlir::Attribute> &ids) {
    for (size_t i = 0; i < res.goals; ++i)
      ids.push_back(
          b.getStringAttr(p.probe.getSymName() + "/" + llvm::Twine(i)));
  };
  // A loop's probes are listed together, and it is independent when all
  // of them hold (#806).
  struct Loop {
    mlir::func::FuncOp fn;
    bool holds = true;
    llvm::SmallVector<mlir::Attribute> ids;
  };
  llvm::MapVector<int64_t, Loop> loops;
  for (size_t k = 0; k < probes.size(); ++k) {
    AccessProbe &p = probes[k];
    const Result &res = results[k];
    ++st.accessProbes;
    st.accessCost += res.cost;
    if (p.loop >= 0) {
      Loop &l = loops[p.loop];
      l.fn = p.fn;
      l.holds = l.holds && res.proved;
      idsOf(p, res, l.ids);
    } else if (res.proved) {
      ++st.disjointPairs;
      llvm::SmallVector<mlir::Attribute> ids;
      idsOf(p, res, ids);
      append(
          p.fn, kDisjoint,
          b.getDictionaryAttr(
              {b.getNamedAttr("a", b.getI64IntegerAttr(p.a)),
               b.getNamedAttr("b", b.getI64IntegerAttr(p.b)),
               b.getNamedAttr("goals", b.getArrayAttr(ids)),
               b.getNamedAttr("engine", b.getStringAttr(
                                            res.smt ? "smt" : "presburger"))}));
    }
    p.probe.erase();
  }
  for (auto &[tag, l] : loops) {
    ++st.loopProbes;
    if (!l.holds)
      continue;
    ++st.independentLoops;
    append(
        l.fn, kIndependent,
        b.getDictionaryAttr({b.getNamedAttr("loop", b.getI64IntegerAttr(tag)),
                             b.getNamedAttr("goals", b.getArrayAttr(l.ids))}));
  }
}

// `--check-vacuity` (ADR 0036, step 7): a goal proved with a trusted
// axiom or an `assume` is solved again with its hypotheses only, without
// the negated goal. If they are unsatisfiable on their own, the goal was
// proved from a contradiction, and that is an error that names the
// trusted items in the unsat core. A goal whose proof used nothing
// trusted is not checked: its hypotheses are its own contracts and code.
constexpr unsigned long long kVacuityMinBudget = 1'000'000;
constexpr unsigned long long kVacuityFactor = 10;

// Narrowing the trusted class (ADR 0098, #758). A goal's premises are
// everything its query was given, which is sound but coarse: a goal that
// never needed an `assume` before it, or a trusted callee's contract,
// still loses its facts. A trusted goal is solved again with every premise
// tracked: the `assume`s, theory axioms and callees' `ensures`, and also
// the function's earlier goals and loop invariants, which a proof can use
// in place of any of them. Its premises are then what the unsat core
// names, with each goal or invariant as `goal <id>`, and classifyTrust
// closes over those. A goal whose tracked solve does not finish in its
// budget keeps every premise, as before. A callee's contract used as the
// definition of a pure call is never tracked, so it stays a premise.
//
// Solving again costs about what the proof did, so only the goals a fact
// rests on by itself are narrowed: a result that fits its type (`nowrap`),
// a callee's precondition at a call (`apart`, `range`, `dereferenceable`
// and the assumes of a `requires`) and a loop invariant (its assume). Then
// each trusted goal their cores name, in rounds, since a fact is only as
// good as those. The facts that rest on every goal of a function, and a
// function's trust as a callee, stay as they were unless every goal of the
// function was narrowed.
constexpr unsigned long long kNarrowMinBudget = 1'000'000;
constexpr unsigned long long kNarrowFactor = 4;

bool narrowsFact(contract::ObligationKind k) {
  using contract::ObligationKind;
  return k == ObligationKind::nooverflow || k == ObligationKind::requires_ ||
         k == ObligationKind::invariant;
}

void narrowTrust(mlir::ModuleOp module, const std::vector<Proof> &proofs,
                 const std::map<Operation *, std::vector<Operation *>> &goalOps,
                 std::vector<Outcome> &outcomes, const Options &options,
                 Stats &st) {
  const ModuleScan scan(module);
  std::vector<std::set<std::string>> items = trustItems(module, outcomes, {});
  // The proof of each trusted goal, by function and goal id.
  std::map<std::pair<std::string, int64_t>, std::vector<const Proof *>> trusted;
  for (const Proof &pr : proofs) {
    if (pr.outcome >= outcomes.size() || items[pr.outcome].empty())
      continue;
    const Outcome &o = outcomes[pr.outcome];
    if (o.status == Status::Proved && !o.generic &&
        o.function == mlir::func::FuncOp(pr.fn).getSymName().str())
      trusted[{o.function, o.goal}].push_back(&pr);
  }
  if (trusted.empty())
    return;
  std::vector<const Proof *> work;
  std::set<std::pair<std::string, int64_t>> asked;
  for (auto &[key, prs] : trusted) {
    bool fact = options.narrowAll || llvm::any_of(prs, [&](const Proof *pr) {
                  return narrowsFact(outcomes[pr->outcome].kind);
                });
    if (!fact)
      continue;
    asked.insert(key);
    work.insert(work.end(), prs.begin(), prs.end());
  }
  // Each function's invariant ops, so that a core's `invariant n` becomes
  // `goal <id>`, as `goal k` does by goalOps.
  std::map<Operation *, llvm::SmallVector<Operation *>> invariants;
  auto idOf = [](Operation *op) -> std::optional<int64_t> {
    if (mlir::isa<mlir::func::FuncOp>(op))
      return -1;
    if (auto g = op->getAttrOfType<mlir::IntegerAttr>("pia.goal"))
      return g.getInt();
    return std::nullopt;
  };
  struct Result {
    bool asked = false;
    bool found = false;
    bool stopped = false; // by the wall clock: a result of the machine
    std::vector<std::string> premises;
    unsigned long long cost = 0;
  };
  auto narrow = [&](const Proof &pr, Result &res) {
    mlir::func::FuncOp fn = pr.fn;
    const Outcome &o = outcomes[pr.outcome];
    auto ops = goalOps.find(fn.getOperation());
    if (ops == goalOps.end())
      return;
    const std::vector<Operation *> &goalsOf = ops->second;
    const llvm::SmallVector<Operation *> &invariantsOf =
        invariants.at(fn.getOperation());
    // The proof's own query, labelled when it was encoded, unless the goal
    // was proved by the fallback with every axiom, or found trusted only
    // through a core of another goal.
    Query q;
    if (pr.tracked && !o.fallback) {
      q = *pr.tracked;
    } else {
      std::vector<Goal> unused;
      q = buildQuery(module, scan, fn, pr.width, static_cast<int>(pr.goal),
                     unused,
                     /*allAxioms=*/o.fallback, /*vacuity=*/false,
                     /*presburgerStage=*/false, nullptr,
                     /*trackPremises=*/true);
    }
    if (q.smtlib.empty() || !q.reached || q.genericProof)
      return;
    res.asked = true;
    std::vector<std::string> core;
    // The proof cache keeps each core under its own key, so a warm build
    // does not solve again (ADR 0032).
    std::string key;
    SolverCost cachedCost;
    bool labelled = !q.axiomAsserts.empty() || !q.premiseAsserts.empty();
    solve::ProofCache cache{options.cacheDir, options.proofMemory};
    if (cache && labelled) {
      // The labels are not in `smtlib`, so they are part of the key.
      std::string text = cat("narrowed premises\n", q.smtlib);
      for (auto &[i, label] : q.premiseAsserts)
        text += cat(i, " ", label, "\n");
      key = goalHash(text, solve::keyedRlimit(cache, options.rlimit),
                     std::string(pia::solver::signature()));
    }
    if (!key.empty() && cacheLookup(cache, key, cachedCost, &core)) {
      // Found: `core` is what the solve below gave.
    } else if (labelled) {
      unsigned long long budget = std::max<unsigned long long>(
          kNarrowMinBudget, kNarrowFactor * o.cost);
      if (options.rlimit)
        budget = std::min<unsigned long long>(budget, options.rlimit);
      z3::context ctx;
      z3::params p(ctx);
      p.set("timeout", std::min(options.timeoutMs, kTrackedTimeoutMs));
      p.set("rlimit", static_cast<unsigned>(
                          std::min<unsigned long long>(budget, UINT_MAX)));
      SolverCost spent;
      try {
        z3::solver plain(ctx);
        std::unique_ptr<z3::solver> t =
            tracked(ctx, plain, q, p, /*premises=*/true);
        if (!t)
          return;
        SolverCost before = solverCost(*t);
        z3::check_result r = t->check();
        spent = solverCost(*t) - before;
        res.cost = spent.rlimit;
        if (r != z3::unsat) {
          // Out of budget or out of time: only the reason says which.
          std::string why = r == z3::unknown ? t->reason_unknown() : "";
          res.stopped = why.find("timeout") != std::string::npos ||
                        why.find("canceled") != std::string::npos;
          return;
        }
        core = coreAxioms(*t);
      } catch (const z3::exception &) {
        return;
      }
      if (!key.empty())
        cacheStore(cache, key, spent, &core);
    }
    std::set<std::string> premises;
    auto goalPremise = [&](Operation *op) {
      if (!op)
        return false;
      std::optional<int64_t> id = idOf(op);
      if (!id)
        return false;
      premises.insert(cat("goal ", *id));
      return true;
    };
    for (const std::string &c : core) {
      llvm::StringRef r(c);
      unsigned k = 0;
      if (r.starts_with("assume ") || r.starts_with("contract ")) {
        premises.insert(c);
      } else if (r.consume_front("goal ")) {
        if (r.getAsInteger(10, k) || k >= goalsOf.size() ||
            !goalPremise(goalsOf[k]))
          return;
      } else if (r.consume_front("invariant ")) {
        if (r.getAsInteger(10, k) || k >= invariantsOf.size() ||
            !goalPremise(invariantsOf[k]))
          return;
      } else {
        premises.insert(cat("axiom ", c));
      }
    }
    for (const std::string &c : q.untrackedContracts)
      premises.insert(cat("contract ", c));
    res.found = true;
    res.premises.assign(premises.begin(), premises.end());
  };
  unsigned threads = options.jobs
                         ? options.jobs
                         : std::max(1u, std::thread::hardware_concurrency());
  if (!module.getContext()->isMultithreadingEnabled())
    threads = 1;
  if (threads > 1)
    module->walk([](mlir::Block *block) { block->recomputeOpOrder(); });
  while (!work.empty()) {
    // Listed before the workers start, which only read them.
    for (const Proof *pr : work) {
      mlir::func::FuncOp fn = pr->fn;
      auto [it, fresh] = invariants.try_emplace(fn.getOperation());
      if (fresh)
        it->second = invariantOps(fn);
    }
    std::vector<Result> results(work.size());
    std::atomic<size_t> next{0};
    auto worker = [&] {
      for (size_t k; (k = next.fetch_add(1)) < work.size();)
        narrow(*work[k], results[k]);
    };
    runWorkers(static_cast<unsigned>(std::min<size_t>(threads, work.size())),
               options.onCallingThread, worker);
    std::vector<const Proof *> more;
    for (size_t k = 0; k < work.size(); ++k) {
      Result &res = results[k];
      st.trustCores += res.asked;
      st.trustCoreCost += res.cost;
      st.trackStopped += res.stopped;
      if (!res.found)
        continue;
      ++st.trustNarrowed;
      Outcome &o = outcomes[work[k]->outcome];
      for (const std::string &p : res.premises) {
        llvm::StringRef r(p);
        int64_t id = 0;
        if (!r.consume_front("goal ") || r.getAsInteger(10, id))
          continue;
        auto it = trusted.find({o.function, id});
        if (it != trusted.end() && asked.insert(it->first).second)
          more.insert(more.end(), it->second.begin(), it->second.end());
      }
      o.premises = std::move(res.premises);
      o.narrowed = true;
    }
    work = std::move(more);
  }
}

void checkVacuity(mlir::ModuleOp module, const std::vector<Proof> &proofs,
                  std::vector<Outcome> &outcomes,
                  std::vector<Operation *> &opOf, const Options &options,
                  Stats &st) {
  const ModuleScan scan(module);
  std::set<std::string> trusted;
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (isTrustedAxiom(fn))
      trusted.insert(fn.getSymName().str());
  auto isTrusted = [&](const std::string &item) {
    return trusted.count(item) || llvm::StringRef(item).starts_with("assume ");
  };
  std::map<size_t, Outcome> failures; // after the outcome they check
  for (const Proof &pr : proofs) {
    const Outcome &o = outcomes[pr.outcome];
    if (o.status != Status::Proved)
      continue;
    if (std::none_of(o.axiomsUsed.begin(), o.axiomsUsed.end(), isTrusted))
      continue;
    std::vector<Goal> unused;
    Query q =
        buildQuery(module, scan, pr.fn, pr.width, static_cast<int>(pr.goal),
                   unused, /*allAxioms=*/false, /*vacuity=*/true);
    if (q.smtlib.empty() || !q.reached)
      continue;
    ++st.vacuityChecks;
    // A contradiction is usually found fast, while showing the hypotheses
    // satisfiable can mean a long search for a model of quantified axioms.
    // So the check gets a budget of its own, from the goal's cost:
    // `unknown` within it leaves the goal proved, counted as unchecked.
    unsigned long long budget = std::max<unsigned long long>(
        kVacuityMinBudget, kVacuityFactor * o.cost);
    if (options.rlimit)
      budget = std::min<unsigned long long>(budget, options.rlimit);
    z3::context ctx;
    z3::params p(ctx);
    p.set("timeout", options.timeoutMs);
    p.set("rlimit", static_cast<unsigned>(
                        std::min<unsigned long long>(budget, UINT_MAX)));
    z3::solver plain(ctx);
    plain.set(p);
    std::vector<std::string> core;
    try {
      plain.from_string(scriptOf(q.smtlib).c_str());
      std::unique_ptr<z3::solver> t = tracked(ctx, plain, q, p);
      z3::solver &s = t ? *t : plain;
      unsigned long long before = rlimitCount(s);
      z3::check_result r = s.check();
      st.vacuityCost += rlimitCount(s) - before;
      if (r == z3::unknown)
        ++st.vacuityUnknown;
      if (r != z3::unsat)
        continue;
      if (t)
        core = coreAxioms(*t);
    } catch (const z3::exception &) {
      ++st.vacuityUnknown;
      continue;
    }
    ++st.vacuous;
    Outcome f;
    f.status = Status::Failed;
    f.kind = o.kind;
    f.where = o.where;
    f.function = o.function;
    f.claim = "the proof is not vacuous";
    std::string named;
    for (const std::string &c : core)
      if (isTrusted(c))
        named += (named.empty() ? "" : ", ") +
                 (llvm::StringRef(c).starts_with("assume ")
                      ? cat("the 'assume' at ", c.substr(7))
                      : c);
    f.method =
        cat("its hypotheses contradict each other, so '", o.claim,
            "' was proved from a contradiction",
            (named.empty() ? std::string(", with no trusted item in the core")
                           : cat(": ", named)));
    failures.emplace(pr.outcome, std::move(f));
  }
  if (failures.empty())
    return;
  std::vector<Outcome> out;
  std::vector<Operation *> ops;
  for (size_t i = 0; i < outcomes.size(); ++i) {
    out.push_back(std::move(outcomes[i]));
    ops.push_back(opOf[i]);
    if (auto it = failures.find(i); it != failures.end()) {
      out.push_back(std::move(it->second));
      ops.push_back(opOf[i]);
    }
  }
  outcomes = std::move(out);
  opOf = std::move(ops);
}

// Whether a goal's hypotheses can hold: the goal's query without its negated
// claim, as --check-vacuity asks it. `sat` gives the parameters' values.
struct Hypotheses {
  bool encoded = false;
  // Whether a spec function in it was left uninterpreted, opaque or past
  // its fuel, so that `sat` is an answer only as far as it unfolds.
  bool partial = false;
  z3::check_result result = z3::unknown;
  std::string reason; // for `unknown`
  std::vector<ModelValue> values;
};

static Hypotheses askHypotheses(mlir::ModuleOp module, const ModuleScan &scan,
                                mlir::func::FuncOp fn, unsigned width,
                                size_t goal, bool allAxioms,
                                const Options &options, Stats &st,
                                Outcome &out) {
  Hypotheses h;
  std::vector<Goal> unused;
  Query q = buildQuery(module, scan, fn, width, static_cast<int>(goal), unused,
                       allAxioms, /*vacuity=*/true);
  if (q.smtlib.empty() || !q.reached)
    return h;
  h.encoded = true;
  h.partial = q.truncated || !q.opaque.empty();
  // A session asks once (#334), and keeps the values of a `sat` and the
  // reason of an `unknown` that ran out of the budget for axioms. The key
  // says the answer is to whether the facts can be met, so it is never read
  // as a goal's proof.
  std::string key;
  if (options.proofMemory) {
    key = goalHash(cat("a value exists\n", q.smtlib), 0,
                   std::string(pia::solver::signature()));
    if (auto e = options.proofMemory->find(key)) {
      if (e->core.size() == 1) {
        h.reason = e->core[0];
      } else {
        h.result = z3::sat;
        for (size_t i = 0; i + 1 < e->core.size(); i += 2)
          h.values.push_back({e->core[i], e->core[i + 1]});
      }
      out.cost = e->cost;
      out.cached = true;
      ++st.cached;
      return h;
    }
  }
  z3::context ctx;
  z3::params p(ctx);
  p.set("timeout", options.timeoutMs);
  // Over a theory's own axioms only `unsat` is an answer, so Z3 does not
  // search for a model of them, which took nearly all of the cost.
  if (allAxioms) {
    p.set("auto_config", false);
    p.set("smt.mbqi", false);
  }
  // Z3's model search over quantified axioms may not stop at the timeout,
  // so a query with axioms has the consistency check's budget (#1027).
  unsigned rlimit = options.rlimit;
  if (!q.axioms.empty())
    rlimit = rlimit ? std::min(rlimit, kTheoryCheckRlimit) : kTheoryCheckRlimit;
  if (rlimit)
    p.set("rlimit", rlimit);
  z3::solver solver(ctx);
  solver.set(p);
  try {
    solver.from_string(scriptOf(q.smtlib).c_str());
    unsigned long long before = rlimitCount(solver);
    auto started = std::chrono::steady_clock::now();
    h.result = solver.check();
    out.ms = msSince(started);
    out.cost = rlimitCount(solver) - before;
    if (h.result == z3::unknown)
      h.reason = solver.reason_unknown();
    if (h.result == z3::sat) {
      solve::SolverCost spent;
      std::vector<std::string> values = solve::counterexampleValues(
          solver, q.symbols, width, solveOptions(options), spent);
      out.cost += spent.rlimit;
      for (size_t i = 0; i < q.decls.size() && i < values.size(); ++i)
        if (!values[i].empty())
          h.values.push_back(
              {q.decls[i].display, displayValue(q.decls[i], values[i])});
    }
  } catch (const z3::exception &e) {
    h.result = z3::unknown;
    h.reason = e.msg();
  }
  ++st.solved;
  st.cost += out.cost;
  if (options.proofMemory &&
      (h.result == z3::sat ||
       (h.result == z3::unknown &&
        h.reason.find("resource") != std::string::npos))) {
    ProofMemory::Entry e;
    e.cost = e.totalCost = out.cost;
    if (h.result == z3::sat)
      for (const ModelValue &v : h.values) {
        e.core.push_back(v.name);
        e.core.push_back(v.value);
      }
    else
      e.core.push_back(h.reason);
    options.proofMemory->store(key, std::move(e));
  }
  return h;
}

std::vector<Wrong> checkExterns(mlir::ModuleOp module, const Options &options,
                                Stats &st) {
  std::vector<Wrong> wrong;
  auto claims = [](mlir::func::FuncOp f) {
    return llvm::any_of(
        f.getBody().getOps<contract::EnsuresOp>(), [](contract::EnsuresOp e) {
          return !mlir::matchPattern(e.getPredicate(), mlir::m_One());
        });
  };
  std::vector<mlir::func::FuncOp> externs;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    if (!f.isExternal() && f->hasAttr("pia.extern") &&
        !f->hasAttr("pia.model") && claims(f))
      externs.push_back(f);
  if (externs.empty())
    return wrong;
  // In a copy, each stub assumes what it promises, as its callers do, and
  // then has a goal to ask for: its hypotheses are its contract and types.
  mlir::OwningOpRef<mlir::ModuleOp> copy(module.clone());
  mlir::SymbolTable symbols(*copy);
  std::vector<mlir::func::FuncOp> stubs;
  for (mlir::func::FuncOp f : externs) {
    auto stub = symbols.lookup<mlir::func::FuncOp>(f.getSymName());
    stub->removeAttr("pia.extern");
    for (auto e : llvm::make_early_inc_range(
             stub.getBody().getOps<contract::EnsuresOp>())) {
      mlir::OpBuilder b(e);
      contract::AssumeOp::create(b, e.getLoc(), e.getPredicate());
      e.erase();
    }
    mlir::OpBuilder b(stub.getBody().back().getTerminator());
    auto no =
        mlir::arith::ConstantOp::create(b, f.getLoc(), b.getBoolAttr(false));
    contract::ObligationOp::create(b, f.getLoc(),
                                   contract::ObligationKind::assert_, no);
    stubs.push_back(stub);
  }
  const ModuleScan scan(*copy);
  for (auto [f, stub] : llvm::zip(externs, stubs)) {
    unsigned width = encodingWidth(*copy, stub, &symbols);
    std::vector<Goal> goals;
    buildQuery(*copy, scan, stub, width, -1, goals);
    if (goals.empty())
      continue;
    Outcome out;
    ++st.vacuityChecks;
    Hypotheses h = askHypotheses(*copy, scan, stub, width, goals.size() - 1,
                                 /*allAxioms=*/false, options, st, out);
    st.vacuityCost += out.cost;
    if (h.result == z3::unknown)
      ++st.vacuityUnknown;
    if (h.result != z3::unsat)
      continue;
    ++st.vacuous;
    out.status = Status::Failed;
    out.kind = contract::ObligationKind::ensures;
    out.where = formatLoc(f.getLoc());
    out.function = f.getSymName().str();
    out.claim = cat("the contract of the extern '", out.function, "' can hold");
    out.method = "what it requires, ensures and says in its types contradict "
                 "each other, so a call of it proves anything";
    wrong.push_back({f, std::move(out)});
  }
  return wrong;
}

void checkCarrier(mlir::ModuleOp module, const ModuleScan &scan,
                  mlir::func::FuncOp fn, unsigned width, size_t goal,
                  const Options &options, Stats &st, Outcome &out) {
  Hypotheses h = askHypotheses(module, scan, fn, width, goal,
                               /*allAxioms=*/false, options, st, out);
  out.status = Status::Failed;
  if (!h.encoded) {
    out.method = "piac could not encode the type's facts";
    out.hint = "name a value of the type with '@witness(e)' after it";
    return;
  }
  if (h.result == z3::sat) {
    out.status = Status::Proved;
    out.method = "smt";
    return;
  }
  if (h.result == z3::unsat) {
    out.method = "no value meets the type's refinements and invariant";
    out.hint = "a model whose sort has no values meets any axioms, "
               "contradictory ones too, so everything that uses the theory "
               "would be proved: give the sort a type that has values";
    return;
  }
  out.method =
      cat("the solver found no value of the type",
          (h.reason.empty() ? std::string() : cat(" (", h.reason, ")")));
  out.hint = "name a value of the type with '@witness(e)' after it, as in "
             "'let sort s = t @witness(e)'";
}

bool checkApplies(mlir::ModuleOp module, const ModuleScan &scan,
                  mlir::func::FuncOp fn, unsigned width, size_t goal,
                  const Options &options, Stats &st, Outcome &out) {
  bool modelled = fn->hasAttr("pia.model");
  Hypotheses h = askHypotheses(module, scan, fn, width, goal,
                               /*allAxioms=*/!modelled, options, st, out);
  std::string axiom =
      fn->getAttrOfType<mlir::StringAttr>("pia.applies").getValue().str();
  std::string requirement =
      fn->getAttrOfType<mlir::StringAttr>("pia.applies_requires")
          .getValue()
          .str();
  if (h.result == z3::sat) {
    AxiomInstance found;
    found.axiom = axiom;
    if (modelled)
      found.model =
          fn->getAttrOfType<mlir::StringAttr>("pia.model").getValue().str();
    found.values = std::move(h.values);
    st.axiomInstances.push_back(std::move(found));
    if (h.partial)
      out.claim += ", as far as its spec functions unfold";
    out.status = Status::Proved;
    out.method = "smt";
    return modelled;
  }
  out.status = Status::Failed;
  if (h.result == z3::unsat) {
    out.method = cat("its requires never holds: ", requirement);
    out.hint = "an axiom that never applies says nothing, and every model "
               "meets it: fix its 'requires', or delete the axiom";
    return true;
  }
  out.method =
      h.encoded
          ? cat("the solver found no values that meet its requires",
                (h.reason.empty() ? std::string() : cat(" (", h.reason, ")")))
          : std::string("piac could not encode its requires");
  return modelled;
}

// A value of a model as a report shows it: a number, `true` or `false`, or
// "" for a value with no such form.
static std::string scalarText(const z3::expr &v, unsigned width) {
  if (v.is_true() || v.is_false())
    return v.is_true() ? "true" : "false";
  if (v.is_bv() && v.is_numeral() && v.get_sort().bv_size() == width)
    return solve::signedDecimal(v.get_decimal_string(0), width);
  if (v.is_numeral())
    return Z3_get_numeral_string(v.ctx(), v);
  return "";
}

void checkRefutable(mlir::ModuleOp module, const ModuleScan &scan,
                    mlir::func::FuncOp fn, mlir::func::FuncOp witness,
                    int witnessGoal, unsigned width, unsigned witnessWidth,
                    size_t goal, const Options &options, Stats &st,
                    Outcome &out) {
  // The theories' constants the lemma names, which the model gives values.
  std::vector<std::string> constants;
  fn.walk([&](mlir::func::CallOp c) {
    std::string callee = c.getCallee().str();
    if (c.getNumOperands() == 0 && !llvm::is_contained(constants, callee))
      constants.push_back(callee);
  });
  std::string reason;
  // Whether the query has a model, `sat`, or none, `unsat`.
  auto ask = [&](const Query &q, unsigned w, const std::string &model) {
    if (q.smtlib.empty() || !q.reached) {
      reason = "piac could not encode the claim";
      return z3::unknown;
    }
    z3::context ctx;
    z3::params p(ctx);
    p.set("timeout", options.timeoutMs);
    unsigned rlimit = options.rlimit;
    if (!q.axioms.empty())
      rlimit =
          rlimit ? std::min(rlimit, kTheoryCheckRlimit) : kTheoryCheckRlimit;
    if (rlimit)
      p.set("rlimit", rlimit);
    z3::solver solver(ctx);
    solver.set(p);
    z3::check_result r = z3::unknown;
    try {
      solver.from_string(scriptOf(q.smtlib).c_str());
      unsigned long long before = rlimitCount(solver);
      auto started = std::chrono::steady_clock::now();
      r = solver.check();
      out.ms += msSince(started);
      out.cost += rlimitCount(solver) - before;
      if (r == z3::unknown)
        reason = solver.reason_unknown();
      if (r == z3::sat && (q.truncated || !q.opaque.empty() || q.lostAxiom)) {
        // Its model may give what was left out a value it does not have.
        reason = "a model leaves out part of a definition or an axiom";
        r = z3::unknown;
      }
      if (r == z3::sat) {
        z3::model m = solver.get_model();
        out.model = model;
        solve::SolverCost spent;
        std::vector<std::string> values = solve::counterexampleValues(
            solver, q.symbols, w, solveOptions(options), spent);
        out.cost += spent.rlimit;
        std::string shown;
        auto show = [&](const std::string &name, const std::string &value) {
          // A value of an abstract sort has no name but the solver's.
          if (!value.empty() && value.find("!val!") == std::string::npos)
            shown += cat(shown.empty() ? "" : ", ", name, " = ", value);
        };
        for (size_t i = 0; i < q.decls.size() && i < values.size(); ++i)
          show(q.decls[i].display, displayValue(q.decls[i], values[i]));
        for (unsigned i = 0; i < m.num_consts(); ++i) {
          z3::func_decl d = m.get_const_decl(i);
          if (llvm::is_contained(constants, d.name().str()))
            show(d.name().str(), scalarText(m.get_const_interp(d), w));
        }
        out.claim += cat(": refuted, as intended",
                         model.empty() ? std::string()
                                       : cat(" in the model '", model, "'"),
                         shown.empty() ? "" : ", at ", shown);
      }
    } catch (const z3::exception &e) {
      reason = e.msg();
      r = z3::unknown;
    }
    ++st.solved;
    return r;
  };
  std::vector<Goal> unused;
  z3::check_result r = z3::unknown;
  if (witness && witnessGoal >= 0)
    r = ask(
        buildQuery(module, scan, witness, witnessWidth, witnessGoal, unused),
        witnessWidth,
        witness->getAttrOfType<mlir::StringAttr>("pia.model").getValue().str());
  // That the claim holds in one model says nothing of the others.
  if (r != z3::sat) {
    unused.clear();
    r = ask(buildQuery(module, scan, fn, width, static_cast<int>(goal), unused,
                       /*allAxioms=*/true),
            width, "");
  }
  out.model.clear();
  st.cost += out.cost;
  if (r == z3::sat) {
    out.status = Status::Proved;
    out.method = "smt";
    return;
  }
  out.status = Status::Failed;
  if (r == z3::unsat) {
    out.method = "it follows from them";
    out.hint = "the theory says more than it should: weaken the axioms, or, "
               "if the claim is meant to hold, make this an ordinary lemma";
    return;
  }
  out.method =
      cat("the solver found no model of the axioms where the claim is false",
          reason.empty() ? std::string() : cat(" (", reason, ")"));
  out.hint = "give the theory a model where the claim is false, which is "
             "tried first";
}

OnePoint findOnePoint(mlir::ModuleOp module, const ModuleScan &scan,
                      mlir::func::FuncOp axiom, const std::string &theory,
                      const Options &options, Stats &st) {
  OnePoint found;
  Query q = buildTheoryQuery(module, scan, axiom, theory);
  if (q.smtlib.empty() || q.lostAxiom) {
    found.reason = "piac could not encode every axiom";
    return found;
  }
  std::string script = scriptOf(q.smtlib);
  // `(declare-sort T.s 0)` -> `(declare-datatypes ((T.s 0)) (((only!0))))`.
  std::set<std::string> points;
  static constexpr llvm::StringLiteral kDecl = "(declare-sort ";
  std::string own = cat(theory.substr(0, theory.find('<')), ".");
  size_t at = 0;
  while ((at = script.find(kDecl.data(), at)) != std::string::npos) {
    size_t from = at + kDecl.size();
    size_t end = script[from] == '|' ? script.find('|', from + 1) + 1
                                     : script.find(' ', from);
    std::string sort = script.substr(from, end - from);
    llvm::StringRef bare = llvm::StringRef(sort).trim('|');
    size_t close = script.find(')', end) + 1;
    if (!bare.starts_with(own)) {
      at = close;
      continue;
    }
    std::string text = cat("(declare-datatypes ((", sort, " 0)) (((only!",
                           points.size(), "))))");
    points.insert(bare.str());
    script.replace(at, close - at, text);
    at += text.size();
  }
  if (points.empty()) {
    // No sort of its own: there is nothing for it to tell apart.
    found.result = z3::unsat;
    return found;
  }
  z3::context ctx;
  z3::params p(ctx);
  p.set("timeout", options.timeoutMs);
  // A one-point model is found, or ruled out, in a few thousand steps or not
  // at all, so the search does not take the consistency check's budget.
  constexpr unsigned kOnePointRlimit = 200000;
  p.set("rlimit", options.rlimit ? std::min(options.rlimit, kOnePointRlimit)
                                 : kOnePointRlimit);
  // Each round of Z3's search for a model adds the values that refute the
  // last one it tried. A function that differs at each value of a u8 takes a
  // round for each, and more budget each time, so the search stops where the
  // theories that have a one-point model were all found.
  constexpr unsigned kOnePointRounds = 4;
  p.set("mbqi.max_iterations", kOnePointRounds);
  z3::solver solver(ctx);
  solver.set(p);
  try {
    solver.from_string(script.c_str());
    unsigned long long before = rlimitCount(solver);
    found.result = solver.check();
    st.cost += rlimitCount(solver) - before;
    if (found.result == z3::unknown)
      found.reason = solver.reason_unknown();
    if (found.result != z3::sat)
      return found;
    // What the model gives each function of the sorts alone.
    z3::model m = solver.get_model();
    unsigned shown = 0;
    for (unsigned i = 0; i < m.size() && shown < 4; ++i) {
      z3::func_decl d = m[i];
      std::string name = d.name().str();
      if (!llvm::StringRef(name).starts_with(own))
        continue;
      z3::expr_vector args(ctx);
      std::string text = name;
      for (unsigned k = 0; k < d.arity(); ++k)
        if (points.count(d.domain(k).name().str())) {
          args.push_back(z3::func_decl(
              ctx, Z3_get_datatype_sort_constructor(ctx, d.domain(k), 0))());
          text += " _";
        }
      if (args.size() != d.arity())
        continue;
      std::string value = scalarText(m.eval(d(args), /*model_completion=*/true),
                                     encodingWidth(module, axiom));
      if (value.empty())
        continue;
      found.shown += cat(shown++ ? ", " : "", text, " = ", value);
    }
  } catch (const z3::exception &e) {
    found.result = z3::unknown;
    found.reason = e.msg();
  }
  return found;
}

} // namespace pia::verify
