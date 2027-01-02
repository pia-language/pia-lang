#include "verify/Jobs.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <optional>
#include <string>
#include <thread>
#include <utility>

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/Builders.h"
#include "pia-solve/Signature.h"
#include "sema/Sema.h"
#include "support/Cat.h"
#include "verify/GoalFile.h"
#include "verify/GoalKey.h"
#include "verify/Solve.h"
#include "verify/Strategy.h"
#include "verify/Workers.h"
#include "z3++.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/PrettyStackTrace.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::verify {

using llvm::APInt;
using solve::goalHash;
using solve::keyed;
using solve::scriptOf;

// --- solver strategies (ADR 0036) ------------------------------------------

std::string strategyOf(mlir::func::FuncOp fn) {
  if (auto s = fn->getAttrOfType<mlir::StringAttr>("pia.solver"))
    return s.getValue().str();
  return "";
}

std::string withStrategy(const std::string &smtlib,
                         const std::string &strategy) {
  if (strategy.empty())
    return smtlib;
  std::string out = smtlib;
  size_t at = out.find("(check-sat)");
  if (at != std::string::npos)
    out.replace(at, 11, cat("(check-sat-using ", strategy, ")"));
  else
    out += cat("(check-sat-using ", strategy, ")\n");
  return out;
}

// --- solving ---------------------------------------------------------------

// What --check-goal-keys compares: the goal's queries, as solving reads them.
static std::string queryHash(const Job &job) {
  return solve::sha256(cat(job.script, "\nfallback\n", job.fallbackScript,
                           "\nwitness\n", job.witnessScript));
}

// Keeps a proved goal's proof under its key, with what a run that finds it
// reports: a goal the proof cache answers costs every query it took (#867).
static void storeByKey(const Job &job, const Options &options,
                       const Outcome &out, const solve::Stats &js) {
  GoalProof p;
  p.method = out.method;
  p.totalCost = js.cost + js.cachedCost;
  p.totalClauses = js.clauses + js.cachedClauses;
  p.cost = std::max(out.cost, p.totalCost);
  p.clauses = std::max(out.clauses, p.totalClauses);
  p.fallback = out.fallback;
  p.axioms = out.axioms;
  p.premises = out.premises;
  p.axiomsUsed = out.axiomsUsed;
  if (options.checkGoalKeys)
    p.query = queryHash(job);
  writeGoalProof(options.cacheDir, job.key, p);
}

solve::Options solveOptions(const Options &options) {
  solve::Options so;
  so.timeoutMs = options.timeoutMs;
  so.rlimit = options.rlimit;
  so.reportCost = options.reportCost;
  so.slice = options.slice == Options::Slice::On ? solve::Options::Slice::On
             : options.slice == Options::Slice::Off
                 ? solve::Options::Slice::Off
                 : solve::Options::Slice::Auto;
  so.cache = {options.cacheDir, options.proofMemory};
  so.trackAxioms = options.trackAxioms;
  so.intBlast = options.intBlast;
  so.presburgerCheck = options.presburgerCheck;
  so.signature = std::string(pia::solver::signature());
  so.budget = options.budget;
  return so;
}

// The job as the solving library sees it; it points into the job.
static solve::Goal goalOf(const Job &job) {
  solve::Goal g;
  g.encoded = job.encoded;
  g.query = &job.query;
  g.script = &job.script;
  g.width = job.width;
  g.autoSlice = job.autoSlice;
  if (job.fallback) {
    g.fallback = &*job.fallback;
    g.fallbackScript = &job.fallbackScript;
  }
  if (job.witness) {
    g.witness = &*job.witness;
    g.witnessScript = &job.witnessScript;
    g.witnessWidth = job.witnessWidth;
  }
  g.strategy = job.strategy;
  return g;
}

std::string displayValue(const Decl &d, const std::string &value) {
  if (d.sort != solve::Sort::F32 && d.sort != solve::Sort::F64)
    return value;
  uint64_t bits = 0;
  if (llvm::StringRef(value).getAsInteger(10, bits))
    return value;
  bool f32 = d.sort == solve::Sort::F32;
  llvm::APFloat x(f32 ? llvm::APFloat::IEEEsingle()
                      : llvm::APFloat::IEEEdouble(),
                  APInt(f32 ? 32 : 64, bits));
  return sema::floatText(x);
}

// What a counterexample calls a value: its name in the program, or nothing for
// one to leave out. The goals that a clause stands whatever another thread does
// (src/syntax/Sides.cpp) are about values that no program names.
static std::string shownName(const std::string &display) {
  llvm::StringRef name(display);
  if (name.ends_with("__pia_x") || name.ends_with("__pia_y"))
    return ""; // the states of all names
  if (name.consume_back("__pia_was"))
    return cat("old ", name.str());
  if (name.consume_front("__pia_a"))
    return cat("what the step is given, ", name.str());
  static const std::pair<const char *, const char *> known[] = {
      {"__pia_e", "the name that changes"},
      {"__pia_is", "its state before that step"},
      {"__pia_v", "its first state"},
      {"__pia_result", "result"}};
  for (auto [from, to] : known)
    if (name == from)
      return to;
  return display;
}

void solveJob(const Job &job, const solve::Options &options, Outcome &out,
              solve::Stats &stats, bool staged, const solve::Verdict *given) {
  solve::Verdict v;
  solve::Goal goal = goalOf(job);
  if (given)
    v = *given;
  else if (staged)
    solve::solveStaged(goal, options, v, stats);
  else
    solve::solve(goal, options, v, stats);
  out.status = v.proved ? Status::Proved : Status::Failed;
  out.method = v.method;
  if (v.proved) {
    out.cost = v.cost;
    out.clauses = v.clauses;
  }
  out.axiomsUsed = std::move(v.axiomsUsed);
  if (v.fallback) {
    out.fallback = true;
    out.axioms = job.fallback->axioms;
  }
  const Query &answer = v.answer == solve::Answer::Witness    ? *job.witness
                        : v.answer == solve::Answer::Fallback ? *job.fallback
                                                              : job.query;
  if (v.answer == solve::Answer::Witness)
    out.model = job.witnessModel;
  if (v.undecided) {
    // A query that stopped unfolding a recursive spec function at its
    // fuel may fail only for want of fuel (#188).
    if (!answer.opaque.empty()) {
      // The source name: a symbol may carry its module or overload.
      std::string f = *answer.opaque.begin();
      // `with` names the generic, not the instance a goal called.
      f = f.substr(0, f.find('<'));
      // Nor the copy of it that stands in the model.
      if (std::string copy = cat(out.model, ".witness."); f.starts_with(copy))
        f = f.substr(copy.size());
      // A named cost is seen by name where a bound names it (ADR 0128).
      llvm::StringRef named(f);
      if (size_t at = named.rfind(".cost."); at != llvm::StringRef::npos)
        out.hint = cat(
            "this function's bound names 'cost of ", named.take_front(at).str(),
            "', so its goals see that cost by name only; add up the "
            "calls of it the body makes, as in 'cost of g x + cost of "
            "g y', or bound the cost without the name");
      else
        out.hint = cat("'", f, "' is opaque here; 'with ", f,
                       "' may prove it (ADR 0063)");
    } else if (answer.truncated)
      out.hint = "a recursive spec function was unfolded only as far as its "
                 "@fuel allows, so this goal may hold; raise @fuel on the "
                 "function or the lemma, or prove the fact by induction in a "
                 "lemma";
  }
  // No spec's body or axiom is asked about. A term the query could not keep
  // is a constant called any!N (numbersOnly).
  if (job.cells && !v.proved)
    out.hint = llvm::StringRef(job.script).contains("any!")
                   ? "this is decided by the ends of the slices alone; where "
                     "they come from memory or a call, say what they are in an "
                     "'assert' before it"
                   : "";
  if (v.withoutAxioms) {
    std::string bare = "the counterexample leaves out the theory axioms this "
                       "goal uses: with them, the solver found no proof and "
                       "built no model (#1539)";
    out.hint = out.hint.empty() ? bare : out.hint + "; " + bare;
  }
  if (v.ownAxioms) {
    std::string own = "the counterexample meets the axioms this goal uses; "
                      "with every axiom of its theories, the solver found "
                      "no proof and no counterexample (ADR 0036)";
    out.hint = out.hint.empty() ? own : cat(out.hint, "; ", own);
  }
  // A goal that failed with a quantifier where it is not negated is asked
  // again with the quantifier's witness named: the lead query, whose model
  // gives every value the counterexample shows. Without its model, the
  // goal's own counterexample stands. A fallback that has no more axioms
  // than the goal is the goal with its specs' bodies shown.
  bool led = false;
  bool own = v.answer == solve::Answer::Goal ||
             (v.answer == solve::Answer::Fallback &&
              job.fallback->axioms.size() == job.query.axioms.size());
  if (!v.proved && v.method == "counterexample" && own &&
      !answer.leadSmtlib.empty()) {
    std::vector<std::string> values;
    const Query &q = answer;
    // With the spec definitions first, which find the model at once
    // where the lead query alone can search to its budget (#618).
    for (const std::string *script : {&q.definedLead, &q.leadSmtlib})
      if (!script->empty() &&
          solve::leadCounterexample(
              *script, q.leadSymbols, job.width, q.quantifiesBuffers,
              job.strategy.empty() && q.axioms.empty() && q.assumes.empty(),
              options, values, stats)) {
        v.values = std::move(values);
        led = true;
        break;
      }
  }
  // A quantifier's witness and the calls at it come first: they say why
  // the claim fails (#1264). The fields only opaque functions read are
  // counted, not listed.
  size_t k = 0;
  std::vector<ModelValue> lead;
  std::string which, lost;
  static const std::vector<Decl> none;
  for (const auto *list :
       {&answer.decls, &answer.witnesses, led ? &answer.leads : &none})
    for (const Decl &d : *list) {
      if (k >= v.values.size())
        break;
      const std::string &given = v.values[k++];
      // A float that no model gives the real value it was read as (#2548).
      if (given.empty()) {
        if (std::string name = shownName(d.display); !name.empty())
          lost += cat(lost.empty() ? "'" : ", '", name, "'");
        continue;
      }
      std::string value = displayValue(d, given);
      if (d.lead && d.display.empty())
        which = value;
      else if (d.folded)
        ++out.folded;
      else if (std::string name = shownName(d.display); !name.empty())
        (d.lead ? lead : out.counterexample).push_back({name, value});
    }
  if (!lost.empty()) {
    std::string says =
        cat("the counterexample leaves out ", lost,
            ", since no float was found for the real value it gives 'to_real'");
    out.hint = out.hint.empty() ? says : cat(out.hint, "; ", says);
  }
  // Which iterations race, and on what (#76).
  size_t other = 0;
  const Race &race = job.query.race;
  if (led && lead.size() >= 3 && !race.buffer.empty() &&
      !llvm::StringRef(which).getAsInteger(10, other) &&
      other < race.others.size()) {
    std::string one = cat(lead[0].name, " = ", lead[0].value);
    std::string two = cat(lead[1].name, " = ", lead[1].value);
    std::string cell = cat(race.buffer, ".[", lead[2].value, "]");
    Race::Kind a = race.here, b = race.others[other];
    std::string says;
    if (a.writes && b.writes) {
      says =
          cat("iterations ", one, " and ", two,
              a.passes || b.passes ? " may both write " : " both write ", cell);
    } else {
      if (!a.writes) {
        std::swap(a, b);
        std::swap(one, two);
      }
      says = cat("iteration ", one, a.passes ? " may write " : " writes ", cell,
                 ", which iteration ", two, b.passes ? " may read" : " reads");
    }
    out.hint = out.hint.empty() ? says : cat(out.hint, "; ", says);
  }
  out.counterexample.insert(out.counterexample.begin(), lead.begin(),
                            lead.end());
}

// `--emit=goals` (ADR 0115): writes the job's goal file to `dir`, named by
// its SHA-256, in place of solving it. Written to a unique file and renamed
// into place, as the proof cache is, since two goals can have one file.
static void writeGoalFile(const Job &job, const solve::Options &options,
                          const std::string &dir, Outcome &out) {
  std::string text = solve::packGoal(solve::writeGoal(goalOf(job), options));
  out.goalFile = solve::sha256(text);
  out.status = Status::Skipped;
  out.method = cat("encoded to ", out.goalFile, ".goal");
  llvm::SmallString<256> path(dir);
  llvm::sys::path::append(path, cat(out.goalFile, ".goal"));
  if (llvm::sys::fs::exists(path))
    return;
  llvm::SmallString<256> tmp;
  int fd;
  if (llvm::sys::fs::createUniqueFile(path + ".%%%%%%%%.tmp", fd, tmp)) {
    out.method = "the goal file could not be written";
    return;
  }
  {
    llvm::raw_fd_ostream os(fd, /*shouldClose=*/true);
    os << text;
  }
  if (llvm::sys::fs::rename(tmp, path))
    llvm::sys::fs::remove(tmp);
}

// Leaves in the counterexample of `job` only the
// values its script still speaks of: any other could be shown to break what
// the function requires.
static void showOnlyAsked(Job &job) {
  const llvm::StringRef script = job.script;
  auto asked = [&](const Decl &d) {
    if (d.folded)
      return false;
    for (size_t at = 0;
         (at = script.find(d.exported, at)) != llvm::StringRef::npos;) {
      at += d.exported.size();
      if (at == script.size() || llvm::StringRef(" )|\n").contains(script[at]))
        return true;
    }
    return false;
  };
  std::erase_if(job.query.decls, [&](const Decl &d) { return !asked(d); });
  job.query.symbols.clear();
  for (const auto *list : {&job.query.decls, &job.query.witnesses})
    for (const Decl &d : *list)
      job.query.symbols.push_back({d.exported, d.sort});
}

// The budget of a guarded goal of a spec function asked without its guards.
// One that needs them does not hold then, and Z3 can search for a model of
// its arrays until the wall clock stops it (#2006), only for the goal to be
// asked again with them. Of 850 such goals of the library and the tests that
// prove without their guards, the dearest takes 4.6M.
constexpr unsigned kUnguardedRlimit = 5000000;

// The budget of the goal that the cells of a task are apart from others. It
// compares the ends of slices, beside the facts about numbers alone
// (numbersOnly).
constexpr unsigned kCellsRlimit = 20000000;

// The budget a job is solved in. The proof cache's keys hold it, so what asks
// the cache for a job before it is encoded has to ask with this one: a hit
// under another budget would leave out the Presburger stage's translation of
// a goal that is then solved.
static unsigned rlimitOf(const Job &job, unsigned rlimit) {
  if (!job.unguarded && !job.cells)
    return rlimit;
  const unsigned own = job.unguarded ? kUnguardedRlimit : kCellsRlimit;
  return rlimit ? std::min(rlimit, own) : own;
}

namespace {

// What a crash on a verifier thread says the thread was at (crash::Reporter).
// Only the signal handler makes the text, so a goal pays a few words for it.
class EncodingTrace : public llvm::PrettyStackTraceEntry {
public:
  explicit EncodingTrace(const PendingJob &job) : job_(job) {}
  void print(llvm::raw_ostream &os) const override {
    mlir::func::FuncOp fn = job_.fn;
    os << "encoding goal " << job_.goal << " of '" << fn.getSymName() << "'\n";
  }

private:
  const PendingJob &job_;
};

class SolvingTrace : public llvm::PrettyStackTraceEntry {
public:
  explicit SolvingTrace(const Outcome &goal) : goal_(goal) {}
  void print(llvm::raw_ostream &os) const override {
    os << "solving the goal at " << goal_.where << " in '" << goal_.function
       << "': " << goal_.claim << "\n";
  }

private:
  const Outcome &goal_;
};

} // namespace

void encodeJobs(mlir::ModuleOp module, const ModuleScan &scan,
                const std::vector<PendingJob> &pending, std::vector<Job> &jobs,
                const Options &options, CoreTerms *coreFile) {
  unsigned threads = options.jobs
                         ? options.jobs
                         : std::max(1u, std::thread::hardware_concurrency());
  // The MLIR context's uniquers lock only when it is multi-threaded.
  if (!module.getContext()->isMultithreadingEnabled())
    threads = 1;
  threads = std::min<size_t>(threads, pending.size());
  if (threads > 1)
    module->walk([](mlir::Block *block) { block->recomputeOpOrder(); });
  auto encode = [&](const PendingJob &p) {
    Job &job = jobs[p.job];
    const EncodingTrace trace(p);
    std::vector<Goal> unused;
    // A goal the proof cache answers needs no Presburger translation.
    auto known = [&](const std::string &smtlib) {
      solve::ProofCache cache{options.cacheDir, options.proofMemory};
      if (!cache || options.presburgerCheck)
        return false;
      std::string key =
          goalHash(keyed(scriptOf(smtlib), job.strategy,
                         /*presburgerStage=*/true),
                   solve::keyedRlimit(cache, rlimitOf(job, options.rlimit)),
                   std::string(pia::solver::signature()));
      return solve::cacheHolds(cache, key);
    };
    job.query = buildQuery(
        module, scan, p.fn, p.width, static_cast<int>(p.goal), unused,
        /*allAxioms=*/false, /*vacuity=*/false,
        // askGuarded's query, which this is, has no Presburger stage.
        options.presburger && !p.guards, known, p.trackPremises, p.guards,
        /*paramDefs=*/false,
        // The fallback shows them, or askGuarded's query does.
        /*showBodies=*/false, coreFile, job.outcome,
        // A goal file is solved as written, with nothing to fall back on,
        // and a task's cells are asked with the numbers alone (#1398).
        /*dropUnrelated=*/options.goalsDir.empty() && !p.trackPremises &&
            !job.cells);
    job.script = scriptOf(job.query.smtlib);
    job.encoded = !job.query.smtlib.empty() && job.query.reached;
    if (job.cells && job.encoded) {
      try {
        job.script = solve::numbersOnly(job.script);
      } catch (const z3::exception &) {
        // The goal is asked with every fact then.
      }
      job.query.defined.clear();
      job.query.quantifiesBuffers = false;
      showOnlyAsked(job);
      return;
    }
    if (!job.query.theories && !job.query.leftUnshown)
      return;
    if (p.witnessFn && job.query.theories) {
      std::vector<Goal> unused3;
      // With the goal's own guards, or the copy assumes what they keep from
      // the goal, and its counterexample is not one to the goal (#973).
      Query wq = buildQuery(module, scan, p.witnessFn, p.witnessWidth,
                            p.witnessGoal, unused3, /*allAxioms=*/false,
                            /*vacuity=*/false, /*presburgerStage=*/false,
                            nullptr, /*trackPremises=*/false, p.guards);
      if (!wq.smtlib.empty() && wq.reached) {
        job.witnessScript = scriptOf(wq.smtlib);
        job.witnessWidth = p.witnessWidth;
        job.witnessModel =
            p.witnessFn->getAttrOfType<mlir::StringAttr>("pia.model")
                .getValue()
                .str();
        // A model of a query that gave a spec function's call any value is
        // no more a counterexample than one that ran out of fuel.
        wq.truncated |= wq.lostSpecCall;
        job.witness = std::move(wq);
      }
    }
    if (p.guardedSpec && !p.guards)
      return;
    std::vector<Goal> unused2;
    Query all =
        buildQuery(module, scan, p.fn, p.width, static_cast<int>(p.goal),
                   unused2, /*allAxioms=*/true, /*vacuity=*/false,
                   /*presburgerStage=*/false, nullptr,
                   /*trackPremises=*/false, p.guards, /*paramDefs=*/false,
                   /*showBodies=*/true, coreFile, job.outcome);
    if (all.axioms.size() > job.query.axioms.size() || job.query.leftUnshown) {
      job.fallbackScript = scriptOf(all.smtlib);
      job.fallback = std::move(all);
    }
  };
  std::atomic<size_t> next{0};
  auto worker = [&] {
    for (size_t k; (k = next.fetch_add(1)) < pending.size();)
      if (!options.budget || !options.budget->stopped())
        encode(pending[k]);
  };
  runWorkers(threads, options.onCallingThread, worker);
}

void releaseText(Job &job) {
  std::string().swap(job.query.smtlib);
  if (job.fallback)
    std::string().swap(job.fallback->smtlib);
  if (job.witness)
    std::string().swap(job.witness->smtlib);
}

size_t scriptBytes(const std::vector<Job> &jobs) {
  size_t n = 0;
  for (const Job &j : jobs)
    n += j.script.size() + j.fallbackScript.size() + j.witnessScript.size() +
         j.query.plain.size() + (j.fallback ? j.fallback->plain.size() : 0);
  return n;
}

double msSince(std::chrono::steady_clock::time_point t) {
  return std::chrono::duration<double, std::milli>(
             std::chrono::steady_clock::now() - t)
      .count();
}

unsigned solveAll(std::vector<Job> &jobs, std::vector<Outcome> &outcomes,
                  const Options &options, Stats &st) {
  if (jobs.empty())
    return 0;
  auto began = std::chrono::steady_clock::now();
  unsigned threads = options.jobs
                         ? options.jobs
                         : std::max(1u, std::thread::hardware_concurrency());
  threads = std::min<size_t>(threads, jobs.size());
  // The largest queries first, so a big one does not start last.
  std::vector<size_t> order(jobs.size());
  for (size_t i = 0; i < order.size(); ++i)
    order[i] = i;
  std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
    return jobs[a].script.size() > jobs[b].script.size();
  });
  // Test only (Options::memoryBallastMb): Z3 terms that make the process
  // large before any goal is solved, kept until the process ends.
  if (options.memoryBallastMb) {
    static z3::context ballastCtx;
    static z3::expr_vector ballast(ballastCtx);
    for (unsigned k = 0; Z3_get_estimated_alloc_size() <
                         static_cast<uint64_t>(options.memoryBallastMb) << 20;
         ++k)
      ballast.push_back(ballastCtx.bv_const((cat("ballast", k)).c_str(), 64) +
                        ballastCtx.bv_val(k, 64));
  }
  solve::Options solving = solveOptions(options);
  std::vector<solve::Stats> js(jobs.size());
  std::atomic<size_t> next{0};
  std::atomic<unsigned> signedVerdicts{0};
  auto worker = [&] {
    for (size_t k; (k = next.fetch_add(1)) < order.size();) {
      if (options.budget && options.budget->stopped())
        return;
      size_t i = order[k];
      auto begin = std::chrono::steady_clock::now();
      Outcome &out = outcomes[jobs[i].outcome];
      const SolvingTrace trace(out);
      if (!options.goalsDir.empty()) {
        writeGoalFile(jobs[i], solving, options.goalsDir, out);
        continue;
      }
      // A signed verdict for exactly this goal file proves it (ADR 0115).
      // Only a proof is taken: a failed goal is solved here, so its
      // counterexample and hints come from this piac.
      if (!options.proofsDir.empty()) {
        std::string file =
            solve::packGoal(solve::writeGoal(goalOf(jobs[i]), solving));
        std::optional<solve::Verdict> v =
            solve::trustedVerdict(options.proofsDir, solve::sha256(file),
                                  solving.signature, options.trustedKeys);
        if (v && v->proved) {
          solveJob(jobs[i], solving, out, js[i], /*staged=*/true, &*v);
          ++signedVerdicts;
          continue;
        }
      }
      solve::Options own = solving;
      own.rlimit = rlimitOf(jobs[i], solving.rlimit);
      solveJob(jobs[i], own, out, js[i], /*staged=*/true);
      // A failed goal's cost is every query it took to find that it fails,
      // which the proved paths do not record for it.
      if (options.reportCost && out.status == Status::Failed && !out.cost) {
        out.cost = js[i].cost;
        out.clauses = js[i].clauses;
      }
      if (!jobs[i].key.empty() && out.status == Status::Proved) {
        if (jobs[i].provedQuery.empty()) {
          storeByKey(jobs[i], options, out, js[i]);
        } else if (jobs[i].provedQuery != queryHash(jobs[i])) {
          out.status = Status::Failed;
          out.method = "its key found the proof of another query";
        }
      }
      out.cached = js[i].cached;
      out.ms = std::chrono::duration<double, std::milli>(
                   std::chrono::steady_clock::now() - begin)
                   .count();
    }
  };
  runWorkers(threads, options.onCallingThread, worker);
  st.signedVerdicts += signedVerdicts;
  for (const solve::Stats &j : js) {
    st.solved += j.solved;
    st.cached += j.cached;
    st.sliced += j.sliced;
    st.unsliced += j.unsliced;
    st.intBlasted += j.intBlasted;
    st.opaque += j.opaque;
    st.presburger += j.presburger;
    st.cost += j.cost;
    st.clauses += j.clauses;
    st.tracked += j.tracked;
    st.trackStopped += j.trackStopped;
    st.trackCost += j.trackCost;
    st.trackClauses += j.trackClauses;
    st.cachedCost += j.cachedCost;
    st.cachedClauses += j.cachedClauses;
  }
  st.solveMs += msSince(began);
  return threads;
}

} // namespace pia::verify
