#include "verify/Solve.h"

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdlib>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>

#include "verify/Opaque.h"
#include "verify/Strategy.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::verify::solve {

std::string signedDecimal(const std::string &unsignedDecimal, unsigned width) {
  llvm::APInt v(width, unsignedDecimal, 10);
  return llvm::toString(v, 10, /*Signed=*/true);
}

// The theory axioms an assertion stands for: `Lip.residual_lip#2` is
// Lip.residual_lip with its second trigger.
std::string axiomOf(llvm::StringRef label) {
  return label.split('#').first.str();
}

// The solver for a query with axioms: its assertions again, each axiom
// tracked by a literal named after it, so that an unsat core names the
// axioms the proof used. Null when the parsed assertions do not line up
// with the query's (then the query is solved untracked).
std::string scriptOf(const std::string &smtlib);

std::unique_ptr<z3::solver> tracked(z3::context &ctx, z3::solver &parsed,
                                    const Query &q, const z3::params &p,
                                    bool premises) {
  (void)parsed;
  std::map<unsigned, std::string> labels = q.axiomAsserts;
  if (premises)
    labels.insert(q.premiseAsserts.begin(), q.premiseAsserts.end());
  if (labels.empty() || q.plain.empty())
    return nullptr;
  z3::solver reread(ctx);
  try {
    reread.from_string(scriptOf(q.plain).c_str());
  } catch (const z3::exception &) {
    return nullptr;
  }
  z3::expr_vector as = reread.assertions();
  if (as.size() != q.asserts)
    return nullptr;
  auto s = std::make_unique<z3::solver>(ctx);
  s->set(p);
  for (unsigned i = 0; i < as.size(); ++i) {
    auto it = labels.find(i);
    if (it == labels.end())
      s->add(as[i]);
    else
      s->add(as[i], ctx.bool_const(("axiom!" + it->second).c_str()));
  }
  return s;
}

// The distinct axioms an unsat core names, in a stable order.
std::vector<std::string> coreAxioms(z3::solver &s) {
  std::set<std::string> names;
  z3::expr_vector core = s.unsat_core();
  for (unsigned i = 0; i < core.size(); ++i) {
    std::string text = core[i].to_string();
    llvm::StringRef n(text);
    n.consume_front("|");
    n.consume_back("|");
    if (n.consume_front("axiom!"))
      names.insert(axiomOf(n));
  }
  return {names.begin(), names.end()};
}

// A model's value for a counterexample. A recursive value (ADR 0047) is
// its constructor and the payload's fields in order, `Node {_, 7, _}`,
// where `_` is a buffer, whose contents the model does not list.
std::string recValue(const z3::expr &e) {
  if (e.is_app()) {
    std::string name = e.decl().name().str();
    if (llvm::StringRef(name).starts_with(kRecPrefix)) {
      if (e.num_args() == 0 && name.find("!val!") != std::string::npos)
        return "_";
      if (e.get_sort().is_datatype()) {
        std::string out = name.substr(name.rfind('.') + 1);
        if (e.num_args() == 0)
          return out;
        out += " {";
        for (unsigned i = 0; i < e.num_args(); ++i)
          out += (i ? ", " : "") + recValue(e.arg(i));
        return out + "}";
      }
    }
    if (e.is_numeral() && e.get_sort().is_bv()) {
      // Two's complement at the query's width.
      unsigned w = e.get_sort().bv_size();
      llvm::APInt v(w, e.get_decimal_string(0), 10);
      return llvm::toString(v, 10, /*Signed=*/true);
    }
  }
  return e.to_string();
}

// What is hashed for the proof cache: the query, the strategy when there
// is one, as the `check-sat-using` that asks for it, and whether the
// Presburger stage is offered the goal. One query can be asked both with
// the stage and without it, as a spec function's goal asked again under its
// guards is (#1189): the stage may prove it where Z3 is asked otherwise, so
// each way keeps its own entry, and a cached goal reports the stage it
// would without the cache.
std::string keyed(const std::string &script, const std::string &strategy,
                  bool presburgerStage) {
  std::string out = script;
  if (!strategy.empty())
    out += "(check-sat-using " + strategy + ")\n";
  if (presburgerStage)
    out += "; presburger\n";
  return out;
}

// The declarations and assertions of a query; the solver is asked for the
// result separately.
std::string scriptOf(const std::string &smtlib) {
  std::string script;
  size_t pos = 0;
  while (pos < smtlib.size()) {
    size_t end = smtlib.find('\n', pos);
    if (end == std::string::npos)
      end = smtlib.size();
    llvm::StringRef line(smtlib.data() + pos, end - pos);
    if (!line.contains("(check-sat)") && !line.contains("(reset)"))
      script.append(line.begin(), line.end()).push_back('\n');
    pos = end + 1;
  }
  return script;
}

// The ids of the uninterpreted constants and functions `e` mentions.
std::vector<unsigned> symbolsOf(const z3::expr &e) {
  std::vector<unsigned> out;
  std::unordered_set<unsigned> seen;
  std::vector<z3::expr> work{e};
  while (!work.empty()) {
    z3::expr x = work.back();
    work.pop_back();
    if (!seen.insert(x.id()).second)
      continue;
    if (x.is_app()) {
      z3::func_decl d = x.decl();
      if (d.decl_kind() == Z3_OP_UNINTERPRETED)
        out.push_back(d.id());
      for (unsigned i = 0; i < x.num_args(); ++i)
        work.push_back(x.arg(i));
    } else if (x.is_quantifier() || x.is_lambda()) {
      work.push_back(x.body());
    }
  }
  return out;
}

// Goal slicing: the assertions the goal can depend on. The encoder asserts
// the goal's negation last. Kept are that assertion and, transitively, every
// assertion that shares a symbol with one already kept. Dropping the rest
// only weakens the hypotheses, so an unsat slice proves the goal.
// `dropsDecl`, when given, is set when some symbol occurs only in dropped
// assertions: the slice leaves out a whole declaration, not just facts
// about symbols the goal can reach.
std::vector<unsigned> sliceOf(const z3::expr_vector &assertions,
                              bool *dropsDecl = nullptr) {
  if (dropsDecl)
    *dropsDecl = false;
  unsigned n = assertions.size();
  std::vector<unsigned> all(n);
  for (unsigned i = 0; i < n; ++i)
    all[i] = i;
  if (n < 2)
    return all;
  std::vector<std::vector<unsigned>> symbols(n);
  std::unordered_map<unsigned, std::vector<unsigned>> users;
  for (unsigned i = 0; i < n; ++i) {
    symbols[i] = symbolsOf(assertions[i]);
    for (unsigned s : symbols[i])
      users[s].push_back(i);
  }
  std::vector<bool> kept(n, false);
  std::unordered_set<unsigned> done;
  std::vector<unsigned> work{n - 1};
  kept[n - 1] = true;
  while (!work.empty()) {
    unsigned a = work.back();
    work.pop_back();
    for (unsigned s : symbols[a]) {
      if (!done.insert(s).second)
        continue;
      for (unsigned b : users[s])
        if (!kept[b]) {
          kept[b] = true;
          work.push_back(b);
        }
    }
  }
  std::vector<unsigned> out;
  for (unsigned i = 0; i < n; ++i)
    if (kept[i])
      out.push_back(i);
  if (dropsDecl)
    for (const auto &entry : users)
      if (!done.count(entry.first)) {
        *dropsDecl = true;
        break;
      }
  return out;
}

// The proof cache's key for a query: everything that decides whether Z3
// proves it within the limit. The solver signature covers the strategy
// ladder, slicing and the rest of this file, which the Z3 version alone
// does not (ADR 0115).
std::string goalHash(const std::string &query, unsigned long long rlimit,
                     const std::string &signature) {
  llvm::SHA256 h;
  h.update("pia-proof-cache v2\n");
  h.update(Z3_get_full_version());
  h.update("\nsolver " + signature);
  h.update("\nrlimit " + std::to_string(rlimit) + "\n");
  h.update(query);
  std::array<uint8_t, 32> digest = h.final();
  return llvm::toHex(digest, /*LowerCase=*/true);
}

static std::string cachePath(const std::string &dir, const std::string &key) {
  llvm::SmallString<256> path(dir);
  llvm::sys::path::append(path, key.substr(0, 2), key);
  return std::string(path);
}

unsigned long long keyedRlimit(const ProofCache &cache,
                               unsigned long long rlimit) {
  return cache.memory ? 0 : rlimit;
}

bool cacheHolds(const ProofCache &cache, const std::string &key) {
  if (cache.memory)
    return cache.memory->find(key).has_value();
  return llvm::sys::fs::exists(cachePath(cache.dir, key));
}

// An entry is `proved <cost> <clauses>`, then any of: `by presburger` for a
// goal the Presburger stage proved, `axioms <name>,...` for the unsat core
// of a goal proved with theory axioms (ADR 0036), and `total <cost>
// <clauses>` for every query the goal took (#867), each on its own line.
bool cacheLookup(const ProofCache &cache, const std::string &key,
                 SolverCost &cost, std::vector<std::string> *core,
                 bool *presburger, SolverCost *total) {
  if (cache.memory) {
    std::optional<ProofMemory::Entry> e = cache.memory->find(key);
    if (!e)
      return false;
    cost = {e->cost, e->clauses};
    if (core)
      core->insert(core->end(), e->core.begin(), e->core.end());
    if (presburger)
      *presburger = e->presburger;
    if (total)
      *total = {e->totalCost, e->totalClauses};
    return true;
  }
  auto buf = llvm::MemoryBuffer::getFile(cachePath(cache.dir, key));
  if (!buf)
    return false;
  llvm::StringRef text = (*buf)->getBuffer().trim();
  if (!text.consume_front("proved "))
    return false;
  auto [first, rest] = text.split('\n');
  // A count pair, `<cost> <clauses>`; an entry written before ADR 0113 has
  // no clause count, and reads as none.
  auto counts = [](llvm::StringRef line, SolverCost &c) {
    auto [rlimit, clauses] = line.trim().split(' ');
    c = SolverCost();
    if (rlimit.getAsInteger(10, c.rlimit))
      return false;
    return clauses.empty() || !clauses.trim().getAsInteger(10, c.clauses);
  };
  if (!counts(first, cost))
    return false;
  bool byFpl = false;
  SolverCost whole = cost;
  llvm::SmallVector<llvm::StringRef> lines;
  rest.split(lines, '\n', -1, false);
  for (llvm::StringRef line : lines) {
    line = line.trim();
    if (line == "by presburger") {
      byFpl = true;
    } else if (line.consume_front("axioms ")) {
      if (!core)
        continue;
      llvm::SmallVector<llvm::StringRef> names;
      line.split(names, ',', -1, false);
      for (llvm::StringRef n : names)
        core->push_back(n.str());
    } else if (line.consume_front("total ")) {
      if (!counts(line, whole))
        return false;
    }
  }
  if (presburger)
    *presburger = byFpl;
  if (total)
    *total = whole;
  return true;
}

// Written to a unique file and renamed into place, so concurrent builds
// sharing a cache never see a partial entry.
void cacheStore(const ProofCache &cache, const std::string &key,
                SolverCost cost, const std::vector<std::string> *core,
                bool presburger, const SolverCost *total) {
  if (cache.memory) {
    ProofMemory::Entry e;
    e.cost = cost.rlimit;
    e.clauses = cost.clauses;
    e.totalCost = total ? total->rlimit : cost.rlimit;
    e.totalClauses = total ? total->clauses : cost.clauses;
    e.presburger = presburger;
    if (core)
      e.core = *core;
    cache.memory->store(key, std::move(e));
    return;
  }
  std::string path = cachePath(cache.dir, key);
  if (llvm::sys::fs::create_directories(llvm::sys::path::parent_path(path)))
    return;
  llvm::SmallString<256> tmp;
  int fd;
  if (llvm::sys::fs::createUniqueFile(path + ".%%%%%%%%.tmp", fd, tmp))
    return;
  {
    llvm::raw_fd_ostream os(fd, /*shouldClose=*/true);
    os << "proved " << cost.rlimit << " " << cost.clauses << "\n";
    if (presburger)
      os << "by presburger\n";
    if (core && !core->empty()) {
      os << "axioms ";
      for (size_t i = 0; i < core->size(); ++i)
        os << (i ? "," : "") << (*core)[i];
      os << "\n";
    }
    if (total)
      os << "total " << total->rlimit << " " << total->clauses << "\n";
  }
  if (llvm::sys::fs::rename(tmp, path))
    llvm::sys::fs::remove(tmp);
}

// Z3's resource count so far in the solver's context.
unsigned long long rlimitCount(z3::solver &solver) {
  z3::stats st = solver.statistics();
  for (unsigned i = 0; i < st.size(); ++i)
    if (st.key(i) == "rlimit count")
      return st.is_uint(i)
                 ? st.uint_value(i)
                 : static_cast<unsigned long long>(st.double_value(i));
  return 0;
}

// Z3's resource count and clause count so far in the solver's context
// (ADR 0113). The SMT core counts its clauses as "mk clause", and the SAT
// solver that the bit-vector tactic hands a quantifier-free query to
// counts them by their size.
SolverCost solverCost(z3::solver &solver) {
  SolverCost c;
  z3::stats st = solver.statistics();
  for (unsigned i = 0; i < st.size(); ++i) {
    std::string key = st.key(i);
    unsigned long long v =
        st.is_uint(i) ? st.uint_value(i)
                      : static_cast<unsigned long long>(st.double_value(i));
    if (key == "rlimit count")
      c.rlimit = v;
    else if (key == "mk clause" || key == "sat mk clause 2ary" ||
             key == "sat mk clause 3ary" || key == "sat mk clause nary")
      c.clauses += v;
  }
  return c;
}

// The budget of the abstract attempt in `solve`: enough for the linear
// reasoning it is for, and small beside the exact query it may save.
constexpr unsigned long long kAbstractRlimit = 500000;
// Its budget where the query has quantifiers and only multiplies (#1804).
// The loop invariant it is for takes 34k there and gave up exactly. Of 26
// library and test files with such goals, the total cost fell with 100k and
// none rose more than about 2%; with 500k, goals it does not prove added up to
// 10%.
constexpr unsigned long long kQuantifiedAbstractRlimit = 100000;

// The budget of the int-blasting attempt in `solve` (ADR 0066). The
// quantifier-free nonlinear goals of the benchmark take at most ~600k; 5M
// leaves comfortable headroom while bounding how long a stalled goal can
// spend before falling through to the bit-blaster (which also gives
// counterexamples).
constexpr unsigned long long kIntBlastRlimit = 5000000;

// The budget of the int-blasting attempt in `solve` for a goal whose only
// quantifiers are theory axioms (#1402). The goal it is for takes 4k there;
// a goal it does not prove spends this before the bit-blaster, and its
// axioms' quantifiers can keep int-blasting searching, so it is kept small.
constexpr unsigned long long kAxiomIntBlastRlimit = 1000000;

// The budget of the attempt at a counterexample without theory axioms
// (#1539), after the queries with them gave up. HashMap's take-twice goal,
// whose context holds Pia.Theory.Assoc's axioms, takes 2.6M there and
// timed out with them; it runs only on goals that already failed.
constexpr unsigned long long kWithoutAxiomsRlimit = 10000000;

// The budget of the attempt in `solve` without array extensionality
// (#1135). The frames it is for, a spec of a record holding buffers of
// slices kept across calls, take 0.25M to 2.7M there in Pia.Mem.Nodes and
// time out with it. Of Nodes' 580 goals over buffers of slices, all but 3
// prove there; each of those spends this before the full query.
constexpr unsigned long long kNonExtensionalRlimit = 4000000;

// The budget of the turn after it, with Z3's `smt` core alone. The goals it
// is for, frames of B+ tree nodes and of Pia.Mem.Nodes whose slices' lengths
// are tied to their fields (#2001), take 0.1M to 2.1M there. It also has what
// the turn before left: that one gives up early on such a goal, and spends
// all it has on one that neither proves.
constexpr unsigned long long kCoreRlimit = 1000000;

// The budget of the attempt in `solve` with a successor bound's cases
// (#1239). Extending a range fact by one point takes 0.17M there and
// timed out without them; a goal they do not help spends this before the
// full query, so it is kept small (4M put five library files over the
// proof gate, Pia.Linalg +16%).
constexpr unsigned long long kSuccessorRlimit = 1000000;
// The budget of the attempt in `solve` that int-blasts a quantified goal in
// Z3's SAT core (#2561). The goals it is for, a range fact extended by a
// point where an array is read at `k - 1` beside `k`, take 7k to 12k there
// and timed out in the SMT core with any budget. Every quantified goal
// tried with 200k, not only those reading neighbours, put 30 library files
// over the proof gate while the total fell by 6%. The proofs it finds in
// tests/verify take at most 19k; a goal it does not prove runs out the
// budget or gives up sooner, so the budget is what such a goal costs
// (#2576).
constexpr unsigned long long kSatCoreRlimit = 25000;
// The attempt with spec definitions over their parameters (#618).
constexpr unsigned long long kDefinedRlimit = 1000000;

// The first rung of the budgets on which a sliced goal's slice and whole
// query take turns (#1514). Of the proof corpus's sliced goals, every slice
// that is the cheaper query proves under it but one of Tokenizer's, at
// 13.7M with a budget of 32M and not with 16M; 4M made that goal six times
// slower. `kSliceLadderTop` is the last rung when the options give no
// budget.
constexpr unsigned long long kSliceRlimit = 32000000;
constexpr unsigned long long kSliceLadderTop = 1200000000;

// Whether a term of `as` is an array of arrays, as a buffer of slices
// is: the sort over which Z3's extensionality axioms multiply (#1135).
bool nestsArrays(const z3::expr_vector &as) {
  std::unordered_set<unsigned> seen;
  std::vector<z3::expr> todo;
  todo.reserve(as.size());
  for (const z3::expr &a : as)
    todo.push_back(a);
  while (!todo.empty()) {
    z3::expr e = todo.back();
    todo.pop_back();
    if (!seen.insert(e.id()).second)
      continue;
    z3::sort s = e.get_sort();
    if (s.is_array() && s.array_range().is_array())
      return true;
    if (e.is_app()) {
      for (unsigned i = 0; i < e.num_args(); ++i)
        todo.push_back(e.arg(i));
    } else if (e.is_quantifier()) {
      todo.push_back(e.body());
    }
  }
  return false;
}

// The wall-clock budget of the tracked solve that finds which axioms a
// proof used (ADR 0036), kTrackedTimeoutMs in Solve.h. It only refines a
// report, so giving up costs nothing but precision: the goal then lists every
// axiom it was given. The rlimit cannot bound it, since Z3 can grow its memory
// for minutes while barely counting resources:
// tests/verify/size_classes.pia:105 took 203 s and 9.7 GB tracked on Z3 5.4.1,
// against 2.7 s for the whole file untracked, and swapped the 7 GB macOS runner
// for 24 minutes. Nor can a budget from the proof's own cost: on
// 2026-12-07, size_classes's tracked solves stopped at the clock having
// counted 622,000, while one of Pia.Scalar's finished in 2 s at 8,500,000,
// 308 times its proof. So what it spends is kept apart from the goal's cost
// (Stats::trackCost), and the solves the clock stops are counted
// (Stats::trackStopped), since the axioms their goals list depend on the
// machine.

bool isSexprSpace(char c) {
  return c == ' ' || c == '\n' || c == '\r' || c == '\t';
}

// The end of the s-expression that starts at `at` in `s`.
size_t sexprEnd(const std::string &s, size_t at) {
  while (at < s.size() && isSexprSpace(s[at]))
    ++at;
  if (at >= s.size())
    return at;
  if (s[at] != '(') {
    while (at < s.size() && !isSexprSpace(s[at]) && s[at] != ')')
      ++at;
    return at;
  }
  int depth = 0;
  for (; at < s.size(); ++at) {
    if (s[at] == '(')
      ++depth;
    if (s[at] == ')' && --depth == 0)
      return at + 1;
  }
  return at;
}

// Whether the operand of `script` that starts at `at` is a literal
// (`#x...`, `#b...` or `(_ bvN w)`).
bool literalAt(const std::string &script, size_t at) {
  while (at < script.size() && isSexprSpace(script[at]))
    ++at;
  if (at >= script.size())
    return false;
  return script[at] == '#' || script.compare(at, 4, "(_ b") == 0;
}

// Whether `script` has a `bvsdiv` or `bvsrem` whose divisor is not a
// literal.
bool dividesByVariable(const std::string &script) {
  for (const char *op : {"(bvsdiv ", "(bvsrem "}) {
    std::string f(op);
    for (size_t at = script.find(f); at != std::string::npos;
         at = script.find(f, at + 1))
      if (!literalAt(script, sexprEnd(script, at + f.size())))
        return true;
  }
  return false;
}

// Whether the s-expression at `at` in `script` evaluates to a constant
// bit-vector, using `constLets` for previously bound constant lets.
// Recognises literals and pure BV ops over constants, so a linear product
// such as `(max u32 + 1) * n` is not misclassified as nonlinear.
bool isConstBVTerm(const std::string &script, size_t at,
                   const std::unordered_set<std::string> &constLets) {
  while (at < script.size() && isSexprSpace(script[at]))
    ++at;
  if (at >= script.size())
    return false;
  if (script[at] == '#' || script.compare(at, 4, "(_ b") == 0)
    return true;
  if (script[at] != '(') {
    size_t end = sexprEnd(script, at);
    return constLets.count(script.substr(at, end - at)) != 0;
  }
  size_t opStart = at + 1;
  while (opStart < script.size() && isSexprSpace(script[opStart]))
    ++opStart;
  size_t opEnd = opStart;
  while (opEnd < script.size() && !isSexprSpace(script[opEnd]) &&
         script[opEnd] != ')' && script[opEnd] != '(')
    ++opEnd;
  llvm::StringRef op(script.data() + opStart, opEnd - opStart);
  if (op != "bvneg" && op != "bvadd" && op != "bvsub" && op != "bvmul" &&
      op != "bvsdiv" && op != "bvsrem" && op != "bvsmod" && op != "bvand" &&
      op != "bvor" && op != "bvxor" && op != "bvshl" && op != "bvashr")
    return false;
  size_t end = sexprEnd(script, at);
  size_t cur = opEnd;
  bool anyArg = false;
  while (cur < end) {
    while (cur < end && isSexprSpace(script[cur]))
      ++cur;
    if (cur >= end || script[cur] == ')')
      break;
    if (!isConstBVTerm(script, cur, constLets))
      return false;
    anyArg = true;
    cur = sexprEnd(script, cur);
  }
  return anyArg;
}

// Whether `script` is nonlinear: it multiplies two terms neither of which
// is a constant, or divides by a term that is not one. Those are the goals
// a bit-blasted multiplier or divider makes slow (ADR 0066).
bool multipliesVariables(const std::string &script) {
  std::unordered_set<std::string> constLets;
  for (size_t i = 0; i < script.size(); ++i) {
    if (script[i] != '(')
      continue;
    if (script.compare(i, 7, "(let ((") == 0) {
      size_t nameStart = i + 7;
      size_t nameEnd = sexprEnd(script, nameStart);
      std::string name = script.substr(nameStart, nameEnd - nameStart);
      if (isConstBVTerm(script, nameEnd, constLets))
        constLets.insert(std::move(name));
      else
        constLets.erase(name);
      continue;
    }
    if (script.compare(i, 8, "(bvsdiv ") == 0 ||
        script.compare(i, 8, "(bvsrem ") == 0) {
      size_t second = sexprEnd(script, i + 8);
      if (!isConstBVTerm(script, second, constLets))
        return true;
      continue;
    }
    if (script.compare(i, 7, "(bvmul ") == 0) {
      size_t first = i + 7;
      if (isConstBVTerm(script, first, constLets))
        continue;
      if (!isConstBVTerm(script, sexprEnd(script, first), constLets))
        return true;
    }
  }
  return false;
}

// Whether the model of `solver`'s last sat makes every assertion true. The
// SMT core's int-blasting can give one that does not (#2537), and such a
// sat says nothing about the goal.
static bool modelHolds(z3::solver &solver) {
  try {
    z3::model m = solver.get_model();
    z3::expr_vector asserted = solver.assertions();
    for (z3::expr a : asserted)
      if (!m.eval(a, /*model_completion=*/true).is_true())
        return false;
    return true;
  } catch (const z3::exception &) {
    return false;
  }
}

// Whether a quantifier of `script` reads an array at an offset of its bound
// variable, `a.[k - 1]` or `a.[k + 1]`: a fact about neighbours, whose
// extension by one point the SMT core cannot decide at 64 bits (#2561).
static bool readsNeighbours(const std::string &script) {
  for (const std::string binder : {"(forall ((", "(exists (("}) {
    size_t len = binder.size();
    for (size_t at = script.find(binder); at != std::string::npos;
         at = script.find(binder, at + 1)) {
      size_t nameStart = at + len;
      size_t nameEnd = sexprEnd(script, nameStart);
      std::string name = script.substr(nameStart, nameEnd - nameStart);
      if (name.empty())
        continue;
      size_t end = sexprEnd(script, at);
      std::string body = script.substr(at, end - at);
      if (body.find("(select ") == std::string::npos)
        continue;
      for (size_t add = body.find("(bvadd "); add != std::string::npos;
           add = body.find("(bvadd ", add + 1)) {
        std::string sum = body.substr(add, sexprEnd(body, add) - add);
        if (sum.find(" " + name + " ") != std::string::npos ||
            sum.find(" " + name + ")") != std::string::npos)
          return true;
      }
    }
  }
  return false;
}

// Whether `script` is eligible for Z3's int-blasting solver (ADR 0066).
// Quantified queries leave int-blasting incomplete and stall on quantified
// definitions, so only quantifier-free nonlinear queries take this path,
// and quantifier-free goals over floats' real values that convert integers.
bool canIntBlast(const std::string &script) {
  if (script.find("(forall") != std::string::npos ||
      script.find("(exists") != std::string::npos ||
      script.find("(lambda") != std::string::npos)
    return false;
  // A goal that compares the real value of an integer with reals, as a
  // float error bound does with `real i` for a loop's index (ADR 0038),
  // goes through bv2int, which bit-blasting decides only by blasting the
  // integer, and int-blasting in milliseconds. Quantified goals of this
  // kind are left to the bit-blaster: int-blasting them crashed piac when
  // a sub-slice was passed to Pia.Float.Error.sum
  // (tests/std/float_error_use.pia, `row_total`). Other goals over reals,
  // such as Pia.Time's ratios, keep the solver they had.
  //
  // A goal with no reals at all that converts to `int`, as a spec over
  // unbounded integers does (Pia.Math's f64 root, whose square needs 106
  // bits), has the same trouble: `int r = 4 * int s + 1` on a u64 did not
  // finish in two minutes under bit-blasting and is immediate int-blasted.
  // Quantified ones stay with the bit-blaster here too: int-blasting
  // tests/verify/spec_locals.pia's made it 14 times slower.
  //
  // A goal that uses the value of a power of two built by `from_bits`
  // (the verifier's pia_pow2_ steps) is left to the bit-blaster: those
  // facts read the exponent field bit by bit, int-blasting turns each bit
  // into a division and a remainder, and it spent 33 s of its budget on
  // Pia.Float.Exp's pow2neg, which the bit-blaster proves in 0.2 s (#650).
  if (script.find("pia_pow2_") != std::string::npos)
    return false;
  bool converts = script.find("(bv2int ") != std::string::npos;
  if (converts && (script.find(".to_real") != std::string::npos ||
                   script.find("Real") == std::string::npos))
    return true;
  return multipliesVariables(script);
}

// Whether the assertion `form` is named for the axiom `name`: as `name`
// itself, or, for an axiom asserted once per trigger, as `name#2`,
// `name#3` and so on. A theory's axiom with two triggers left its second
// copy behind, so a goal beside it was never int-blasted (#1472).
bool namesAxiom(std::string_view form, const std::string &name) {
  for (std::string_view open : {":named |", ":named "}) {
    std::string head = std::string(open) + name;
    for (size_t at = form.find(head); at != std::string_view::npos;
         at = form.find(head, at + 1)) {
      size_t end = at + head.size();
      if (end < form.size() && form[end] == '#') {
        ++end;
        while (end < form.size() && std::isdigit((unsigned char)form[end]))
          ++end;
      }
      bool quoted = open.back() == '|';
      if (quoted && end < form.size() && form[end] == '|')
        ++end;
      else if (quoted)
        continue;
      if (end < form.size() && form[end] == ')')
        return true;
    }
  }
  return false;
}

// `script` without its top-level assertions named for one of `axioms`,
// the theory axioms a goal is given (ADR 0036), or "" when nothing else
// is left out, so that what remains can be asked whether it could be
// int-blasted (#1402).
// Whether the claim, the last of `as`, applies a function of a theory one
// of `axioms` belongs to, directly or through the constants the query
// defines, `(= pia_3 (Clock.time pia_2))`: `Pia.Theory.Assoc.Assoc.has<..>`
// belongs to the theory of `Pia.Theory.Assoc.Assoc.put_has<u16, u8>`, its
// name to the last dot before any type arguments (#1539).
bool claimAppliesTheory(const z3::expr_vector &as,
                        const std::vector<std::string> &axioms) {
  std::map<unsigned, z3::expr> defs;
  for (unsigned i = 0; i + 1 < as.size(); ++i) {
    z3::expr a = as[i];
    if (a.is_app() && a.decl().decl_kind() == Z3_OP_EQ && a.num_args() == 2 &&
        a.arg(0).is_const() &&
        a.arg(0).decl().decl_kind() == Z3_OP_UNINTERPRETED)
      defs.emplace(a.arg(0).decl().id(), a.arg(1));
  }
  z3::expr claim = as[as.size() - 1];
  std::set<std::string> theories;
  for (const std::string &a : axioms) {
    std::string name = a.substr(0, a.find('<'));
    if (size_t dot = name.rfind('.'); dot != std::string::npos)
      theories.insert(name.substr(0, dot + 1));
  }
  std::vector<z3::expr> todo{claim};
  std::set<unsigned> seen;
  while (!todo.empty()) {
    z3::expr e = todo.back();
    todo.pop_back();
    if (!seen.insert(e.id()).second)
      continue;
    if (e.is_quantifier()) {
      todo.push_back(e.body());
      continue;
    }
    if (!e.is_app())
      continue;
    // A value of a theory's sort, such as a map's spec field passed to
    // `valid`, is a handle the claim cannot look into: only what a theory
    // function says of it, `has m x`, decides anything.
    std::string sort = e.get_sort().to_string();
    if (std::any_of(theories.begin(), theories.end(),
                    [&](const std::string &t) {
                      return sort.find(t) != std::string::npos;
                    }))
      continue;
    if (e.is_const())
      if (auto d = defs.find(e.decl().id()); d != defs.end())
        todo.push_back(d->second);
    std::string f = e.decl().name().str();
    for (const std::string &t : theories)
      if (f.rfind(t, 0) == 0 || f.find("." + t) != std::string::npos)
        return true;
    for (unsigned i = 0; i < e.num_args(); ++i)
      todo.push_back(e.arg(i));
  }
  return false;
}

std::string withoutAxioms(const std::string &script,
                          const std::vector<std::string> &axioms) {
  if (axioms.empty())
    return "";
  static const std::string assertOpen = "(assert ";
  std::string out;
  bool dropped = false;
  size_t from = 0;
  for (size_t at = script.find(assertOpen); at != std::string::npos;
       at = script.find(assertOpen, at + 1)) {
    size_t end = sexprEnd(script, at);
    std::string_view form(script.data() + at, end - at);
    bool isAxiom = false;
    for (const std::string &name : axioms)
      if (namesAxiom(form, name)) {
        isAxiom = true;
        break;
      }
    if (!isAxiom) {
      at = end - 1;
      continue;
    }
    out.append(script, from, at - from);
    from = end;
    at = end - 1;
    dropped = true;
  }
  if (!dropped)
    return "";
  out.append(script, from, std::string::npos);
  return out;
}

// `script` with only what it says of numbers and truth values: each term that
// reads an array, a record or a function the query does not define, and each
// quantified claim, becomes a constant that may have any value. Of the facts,
// those stay that share a constant with the claim, or with one that stays,
// apart from the paths they hold on. So it says less than `script`, and what
// proves its claim proves that one's.
std::string numbersOnly(const std::string &script) {
  z3::context ctx;
  z3::solver from(ctx), to(ctx);
  from.from_string(script.c_str());
  auto scalar = [](const z3::expr &e) {
    return e.is_bool() || e.is_bv() || e.is_arith();
  };
  std::unordered_map<unsigned, z3::expr> made;
  // Keeps every term alive, so that no two share a number.
  z3::expr_vector kept(ctx);
  auto say = [&](const z3::expr &root) {
    std::vector<z3::expr> todo{root};
    while (!todo.empty()) {
      const z3::expr e = todo.back();
      if (made.contains(e.id())) {
        todo.pop_back();
        continue;
      }
      bool plain = e.is_app() && (e.num_args() == 0 ||
                                  e.decl().decl_kind() != Z3_OP_UNINTERPRETED);
      for (unsigned i = 0; plain && i < e.num_args(); ++i)
        plain = scalar(e.arg(i));
      z3::expr as = e;
      if (!plain) {
        as = ctx.constant(("any!" + std::to_string(made.size())).c_str(),
                          e.get_sort());
      } else if (e.num_args()) {
        z3::expr_vector args(ctx);
        bool ready = true;
        for (unsigned i = 0; i < e.num_args(); ++i) {
          auto it = made.find(e.arg(i).id());
          if (it == made.end()) {
            todo.push_back(e.arg(i));
            ready = false;
          } else if (ready) {
            args.push_back(it->second);
          }
        }
        if (!ready)
          continue;
        as = e.decl()(args);
      }
      kept.push_back(e);
      made.emplace(e.id(), as);
      todo.pop_back();
    }
    return made.at(root.id());
  };
  const z3::expr_vector read = from.assertions();
  if (read.empty())
    return script;
  std::vector<z3::expr> facts;
  facts.reserve(read.size());
  for (const z3::expr &fact : read)
    facts.push_back(say(fact));
  // A fact is `path => what holds there`, and the claim `path and not it`.
  std::vector<std::vector<unsigned>> names;
  for (const z3::expr &f : facts) {
    const Z3_decl_kind kind = f.is_app() ? f.decl().decl_kind() : Z3_OP_TRUE;
    const bool guarded =
        f.is_app() && f.num_args() == 2 &&
        kind == (&f == &facts.back() ? Z3_OP_AND : Z3_OP_IMPLIES);
    std::vector<z3::expr> todo{guarded ? f.arg(1) : f};
    std::set<unsigned> seen;
    names.emplace_back();
    while (!todo.empty()) {
      const z3::expr e = todo.back();
      todo.pop_back();
      if (!seen.insert(e.id()).second)
        continue;
      if (e.is_const() && e.decl().decl_kind() == Z3_OP_UNINTERPRETED)
        names.back().push_back(e.id());
      for (unsigned i = 0; i < e.num_args(); ++i)
        todo.push_back(e.arg(i));
    }
  }
  std::set<unsigned> about(names.back().begin(), names.back().end());
  std::vector<bool> stays(facts.size());
  stays.back() = true;
  for (bool grew = true; grew;) {
    grew = false;
    for (size_t i = 0; i < facts.size(); ++i) {
      if (stays[i] ||
          llvm::none_of(names[i], [&](unsigned n) { return about.count(n); }))
        continue;
      stays[i] = grew = true;
      about.insert(names[i].begin(), names[i].end());
    }
  }
  for (size_t i = 0; i < facts.size(); ++i)
    if (stays[i])
      to.add(facts[i]);
  std::string out = to.to_smt2();
  if (size_t end = out.rfind("(check-sat)"); end != std::string::npos)
    out.resize(end);
  return out;
}

// `script` with each copy of a type parameter's unknown size replaced by
// the size itself. The verifier gives every use of `size_of t` in a proof
// over sorts a constant of its own, `pia_sz…`, asserted equal to
// `pia.size_of<t>` (#1513); bit-blasting then builds a 132-bit divider and
// multiplier for each copy, since Z3 cannot share circuits over terms it
// learns are equal only after blasting: 1.6M clauses a goal in
// Pia.Mem.Heap's take (#1573). Only the bit-blasted queries read the
// script this way. Int-blasting keeps the copies, which it proves
// where the shared form stalled (tests/modules/Inputs/sized_exported.pia,
// `count`). A copy is the value of a call, with no arguments, of the size
// theory's constant, so it is the size wherever it is used, whatever path
// asserts the equality.
std::string sharedSizes(const std::string &script) {
  if (script.find("(= pia_sz") == std::string::npos)
    return script;
  // `(= pia_szK <size>)`, the size bare or quoted in bars.
  std::unordered_map<std::string, std::string> copies;
  const std::string head = "(= pia_sz";
  for (size_t at = script.find(head); at != std::string::npos;
       at = script.find(head, at + 1)) {
    size_t var = at + 3;
    size_t varEnd = script.find(' ', var);
    if (varEnd == std::string::npos)
      break;
    size_t sz = varEnd + 1;
    size_t szEnd;
    if (script.compare(sz, 13, "|pia.size_of<") == 0) {
      szEnd = script.find('|', sz + 1);
      if (szEnd == std::string::npos)
        continue;
      ++szEnd;
    } else if (script.compare(sz, 12, "pia.size_of<") == 0) {
      szEnd = sz;
      while (szEnd < script.size() && !isSexprSpace(script[szEnd]) &&
             script[szEnd] != ')' && script[szEnd] != '(')
        ++szEnd;
    } else {
      continue;
    }
    copies[script.substr(var, varEnd - var)] = script.substr(sz, szEnd - sz);
  }
  if (copies.empty())
    return script;
  std::string out;
  out.reserve(script.size());
  for (size_t i = 0; i < script.size();) {
    bool boundary = i == 0 || isSexprSpace(script[i - 1]) ||
                    script[i - 1] == '(' || script[i - 1] == ')';
    if (!boundary || script.compare(i, 6, "pia_sz") != 0) {
      out += script[i++];
      continue;
    }
    size_t end = i;
    while (end < script.size() && !isSexprSpace(script[end]) &&
           script[end] != ')' && script[end] != '(')
      ++end;
    auto it = copies.find(script.substr(i, end - i));
    // The declaration keeps its name: nothing uses it after the rewrite.
    bool declared =
        i >= 15 && script.compare(i - 15, 15, "(declare-const ") == 0;
    if (it != copies.end() && !declared)
      out += it->second;
    else
      out.append(script, i, end - i);
    i = end;
  }
  return out;
}

// `script` with each shift left by a literal amount written as the product
// by its power of two, which is the same bits. Int-blasting reads a product
// as one, but a shift as a term of its own, so an equation that relates
// `c << 26` to `67108864 * c`, such as a postcondition assumed for the next
// one, sent it searching until its budget ran out (#1005). Only the
// int-blasting attempt reads it: the bit-blaster does better with the shift,
// and encoding every such shift as a product made Pia.Compress.Huffman's
// `get16`, `lo | (hi << 8)`, cost 14% more to prove.
std::string shiftsAsProducts(const std::string &script) {
  static const std::string shl = "(bvshl ";
  std::string out;
  size_t from = 0;
  for (size_t at = script.find(shl); at != std::string::npos;
       at = script.find(shl, at + 1)) {
    size_t lhsEnd = sexprEnd(script, at + shl.size());
    size_t amountAt = lhsEnd;
    while (amountAt < script.size() && isSexprSpace(script[amountAt]))
      ++amountAt;
    size_t amountEnd = sexprEnd(script, amountAt);
    if (amountEnd >= script.size() || script[amountEnd] != ')' ||
        amountEnd - amountAt < 3 || script[amountAt] != '#')
      continue;
    char base = script[amountAt + 1];
    if (base != 'x' && base != 'b')
      continue;
    unsigned digitBits = base == 'x' ? 4 : 1;
    std::string digits = script.substr(amountAt + 2, amountEnd - amountAt - 2);
    size_t width = digits.size() * digitBits;
    size_t first = digits.find_first_not_of('0');
    // The amount, or `width` for any amount past it.
    size_t amount = 0;
    if (first != std::string::npos) {
      std::string significant = digits.substr(first);
      if (significant.size() * digitBits > 20)
        amount = width;
      else
        amount = std::min<size_t>(
            width, std::stoul(significant, nullptr, digitBits == 4 ? 16 : 2));
    }
    // The power of two in the amount's own width, so of the operand's.
    std::string factor(digits.size(), '0');
    if (amount < width) {
      size_t digit = digits.size() - 1 - amount / digitBits;
      factor[digit] = "0123456789abcdef"[1u << (amount % digitBits)];
    }
    out.append(script, from, at - from);
    out += "(bvmul #";
    out += base;
    out += factor;
    out += shiftsAsProducts(
        script.substr(at + shl.size() - 1, lhsEnd - (at + shl.size() - 1)));
    out += ")";
    from = amountEnd + 1;
    at = amountEnd;
  }
  if (from == 0)
    return script;
  out.append(script, from, std::string::npos);
  return out;
}

// `script` with `s < b + 1` inside its quantifiers stated beside its two
// cases, `s < b or s = b`, or empty when it has no such comparison. The two
// say the same thing, and `s < b + 1` stays, so the conjunction is exact
// even where `b + 1` wraps. Z3's bit-vector solver cannot cheaply tell that
// a skolem below `b + 1` and not below `b` is `b`: their bits are equal
// only through the carry chain, so the equality never reaches congruence
// closure, and a fact stated at `b` (`x.[b] = y.[b + 1]`) never meets the
// skolem's terms. Extending `forall (u in lo .. e). b.[u] = a.[u + 1]` by
// the point `e` gave up after 60 s on one quantifier instance; with the
// cases it takes milliseconds. Stated in every query, the cases slowed
// other goals as much (Pia.Par's `most` invariant, Pia.Mem.BtreeWalk's
// `uniq_all` timed out), so they are an attempt of their own.
//
// A lower bound that is a predecessor, `b - 1 <= s`, is the same step taken
// down, as a loop that walks down grows its range: it is stated beside
// `s = b - 1 or b <= s`, which it implies even where `b - 1` wraps. Without
// them, extending `forall (i in e .. hi). now.[i + 1] = was.[i]` down to
// `e - 1`, with the fact at `e - 1` assumed, gave up after 20 s; with them
// it takes milliseconds (#2011). The case `s = b - 1` helps only where the
// hypotheses read an array at `b - 1`, which may be another `let` name for
// the same term.
//
// The exporter binds every term with `let`, so `b + 1` is
// `(let ((tmp_N (bvadd b #x..1))) ...` and the bound `(bvslt s tmp_N)`, or
// `(bvsgt tmp_N s)`, inside that `let`'s body, where `b` is still in scope.
// `b - 1` is `(bvadd b tmp_M)`, with `tmp_M` bound to `(bvneg #x..1)`, and
// its bound `(bvsle tmp_N s)` or `(bvsge s tmp_N)`.
std::string successorCases(const std::string &script) {
  if (script.find("(forall") == std::string::npos &&
      script.find("(exists") == std::string::npos)
    return std::string();
  auto isOne = [](llvm::StringRef t) {
    if (!t.consume_front("#x") && !t.consume_front("#b"))
      return false;
    t = t.ltrim('0');
    return t == "1";
  };
  // `-1`, as a literal of all ones or as the `let` name of `(bvneg 1)`.
  llvm::StringSet<> negOnes;
  auto isNegOne = [&](llvm::StringRef t) {
    if (negOnes.contains(t))
      return true;
    if (t.consume_front("#x"))
      return !t.empty() && t.find_first_not_of("fF") == llvm::StringRef::npos;
    if (t.consume_front("#b"))
      return !t.empty() && t.find_first_not_of('1') == llvm::StringRef::npos;
    return false;
  };
  // Each `let` name bound to an increment, with what it increments, and
  // each bound to a decrement, with what it decrements.
  llvm::StringMap<std::string> succ, pred;
  static const std::string let = "(let ((";
  for (size_t at = script.find(let); at != std::string::npos;
       at = script.find(let, at + 1)) {
    size_t nameAt = at + let.size();
    size_t nameEnd = sexprEnd(script, nameAt);
    size_t termAt = nameEnd;
    while (termAt < script.size() && isSexprSpace(script[termAt]))
      ++termAt;
    static const std::string neg = "(bvneg ";
    if (script.compare(termAt, neg.size(), neg) == 0) {
      size_t oneAt = termAt + neg.size();
      size_t oneEnd = sexprEnd(script, oneAt);
      if (oneEnd < script.size() && script[oneEnd] == ')' &&
          isOne(llvm::StringRef(script.data() + oneAt, oneEnd - oneAt)))
        negOnes.insert(
            llvm::StringRef(script.data() + nameAt, nameEnd - nameAt));
      continue;
    }
    static const std::string add = "(bvadd ";
    if (script.compare(termAt, add.size(), add) != 0)
      continue;
    size_t lhsAt = termAt + add.size();
    size_t lhsEnd = sexprEnd(script, lhsAt);
    size_t rhsAt = lhsEnd;
    while (rhsAt < script.size() && isSexprSpace(script[rhsAt]))
      ++rhsAt;
    size_t rhsEnd = sexprEnd(script, rhsAt);
    if (rhsEnd >= script.size() || script[rhsEnd] != ')')
      continue;
    llvm::StringRef lhs(script.data() + lhsAt, lhsEnd - lhsAt);
    llvm::StringRef rhs(script.data() + rhsAt, rhsEnd - rhsAt);
    lhs = lhs.trim();
    llvm::StringRef name(script.data() + nameAt, nameEnd - nameAt);
    if (llvm::StringRef base = isOne(rhs)   ? lhs
                               : isOne(lhs) ? rhs
                                            : "";
        !base.empty() && !base.contains('('))
      succ[name] = base.str();
    else if (llvm::StringRef down = isNegOne(rhs)   ? lhs
                                    : isNegOne(lhs) ? rhs
                                                    : "";
             !down.empty() && !down.contains('('))
      pred[name] = down.str();
  }
  if (succ.empty() && pred.empty())
    return std::string();
  // The extents of the goal's quantifiers, where a bound is rewritten. The
  // goal is the last assertion. A hypothesis's bounds are left alone: the
  // goals the cases are for are a range `forall` grown by a point, and
  // casing every assumed range as well only made failed attempts costlier.
  size_t goalAt = script.rfind("(assert ");
  if (goalAt == std::string::npos)
    return std::string();
  // The indices the hypotheses read an array at. The case `s = b` helps
  // only when they state something at `b` itself, such as `x.[b] = y.[b +
  // 1]`; without such a fact the attempt would only spend its budget.
  llvm::StringSet<> readAt;
  static const std::string select = "(select ";
  for (size_t at = script.find(select); at != std::string::npos && at < goalAt;
       at = script.find(select, at + 1)) {
    size_t arrEnd = sexprEnd(script, at + select.size());
    size_t idxAt = arrEnd;
    while (idxAt < script.size() && isSexprSpace(script[idxAt]))
      ++idxAt;
    size_t idxEnd = sexprEnd(script, idxAt);
    if (idxEnd < script.size() && script[idxEnd] == ')')
      readAt.insert(llvm::StringRef(script.data() + idxAt, idxEnd - idxAt));
  }
  // What the hypotheses read an array one below: the case `s = b - 1`
  // helps only when they state something at `b - 1`, under any name.
  llvm::StringSet<> readBelow;
  for (const auto &r : readAt)
    if (auto it = pred.find(r.getKey()); it != pred.end())
      readBelow.insert(it->second);
  std::vector<std::pair<size_t, size_t>> bodies;
  for (const char *q : {"(forall", "(exists"})
    for (size_t at = script.find(q, goalAt); at != std::string::npos;
         at = script.find(q, at + 1))
      bodies.emplace_back(at, sexprEnd(script, at));
  auto inside = [&](size_t at) {
    for (auto [from, to] : bodies)
      if (from < at && at < to)
        return true;
    return false;
  };
  std::string out;
  size_t copied = 0;
  static const std::string cmp = "(bvs";
  for (size_t at = script.find(cmp); at != std::string::npos;
       at = script.find(cmp, at + 1)) {
    bool lt = script.compare(at, 7, "(bvslt ") == 0;
    bool gt = !lt && script.compare(at, 7, "(bvsgt ") == 0;
    bool le = script.compare(at, 7, "(bvsle ") == 0;
    bool ge = !le && script.compare(at, 7, "(bvsge ") == 0;
    if (!lt && !gt && !le && !ge)
      continue;
    size_t aAt = at + 7;
    size_t aEnd = sexprEnd(script, aAt);
    size_t bAt = aEnd;
    while (bAt < script.size() && isSexprSpace(script[bAt]))
      ++bAt;
    size_t bEnd = sexprEnd(script, bAt);
    if (bEnd >= script.size() || script[bEnd] != ')')
      continue;
    llvm::StringRef a = llvm::StringRef(script.data() + aAt, aEnd - aAt).trim();
    llvm::StringRef b(script.data() + bAt, bEnd - bAt);
    if (le || ge) {
      // `b - 1 <= s`, or `s >= b - 1`: its cases are `s = b - 1` and
      // `b <= s`, which it implies even where `b - 1` wraps.
      llvm::StringRef bound = le ? a : b, s = le ? b : a;
      auto it = pred.find(bound);
      if (it == pred.end() || s.contains('(') || !inside(at) ||
          !readBelow.contains(it->second))
        continue;
      out.append(script, copied, at - copied);
      out += "(and ";
      out.append(script, at, bEnd + 1 - at);
      out += " (or (= ";
      out += s;
      out += " ";
      out += bound;
      out += ") (bvsle ";
      out += it->second;
      out += " ";
      out += s;
      out += ")))";
      copied = bEnd + 1;
      at = bEnd;
      continue;
    }
    // `s < b + 1`, or `b + 1 > s`.
    llvm::StringRef bound = lt ? b : a, s = lt ? a : b;
    auto it = succ.find(bound);
    if (it == succ.end() || s.contains('(') || !inside(at) ||
        !readAt.contains(it->second))
      continue;
    const std::string &base = it->second;
    out.append(script, copied, at - copied);
    out += "(and ";
    out.append(script, at, bEnd + 1 - at);
    out += " (or (bvslt ";
    out += s;
    out += " ";
    out += base;
    out += ") (= ";
    out += s;
    out += " ";
    out += base;
    out += ")))";
    copied = bEnd + 1;
    at = bEnd;
  }
  if (copied == 0)
    return std::string();
  out.append(script, copied, std::string::npos);
  return out;
}

// `script` with signed division, remainder and multiplication as the
// uninterpreted functions `pia.sdiv`, `pia.srem` and `pia.mul` over its
// `width`-bit integers, or empty when they would not make it easier.
std::string abstractArithmetic(const std::string &script, unsigned width) {
  static const std::pair<const char *, const char *> ops[] = {
      {"(bvsdiv ", "(pia.sdiv "},
      {"(bvsrem ", "(pia.srem "},
      {"(bvmul ", "(pia.mul "}};
  // Only a query that divides by a value that is not a constant, where the
  // divider dominates, while Z3 simplifies a division by a constant; or one
  // with quantifiers that multiplies two such values. A query that only
  // multiplies is decided by int-blasting, but not a quantified one
  // (canIntBlast), and bit-blasting `k * k` at 132 bits for each instance
  // gave up on `forall k. ys.[k] = k * k` in a loop that writes `i * i`,
  // whose proof needs nothing about the product (#1804).
  bool quantified = script.find("(forall") != std::string::npos ||
                    script.find("(exists") != std::string::npos;
  if (!dividesByVariable(script) &&
      !(quantified && multipliesVariables(script)))
    return "";
  std::string out = script;
  bool any = false;
  for (auto [from, to] : ops) {
    std::string f(from), t(to);
    for (size_t at = out.find(f); at != std::string::npos;
         at = out.find(f, at + t.size())) {
      out.replace(at, f.size(), t);
      any = true;
    }
  }
  if (!any)
    return "";
  std::string bv = "(_ BitVec " + std::to_string(width) + ")";
  std::string decls;
  for (const char *name : {"pia.sdiv", "pia.srem", "pia.mul"})
    decls += std::string("(declare-fun ") + name + " (" + bv + " " + bv + ") " +
             bv + ")\n";
  return decls + out;
}

// Decides one goal in a Z3 context of its own, so jobs can run on any
// thread. The rlimit makes the result independent of which thread, and of
// how busy the machine is.
// The values a model gives the symbols a counterexample reports, with
// bit-vectors of `width` bits read as signed.
std::vector<std::string> modelValues(z3::context &ctx, z3::model &m,
                                     const std::vector<Symbol> &symbols,
                                     unsigned width) {
  auto value = [&](const Symbol &d) -> std::string {
    const char *name = d.exported.c_str();
    if (d.sort == Sort::Uninterpreted) {
      // A value of a theory's sort: Z3 names the model's elements, such as
      // `Lip.layer!val!0`; two names that differ are different values.
      for (unsigned i = 0; i < m.num_consts(); ++i)
        if (m.get_const_decl(i).name().str() == d.exported)
          return recValue(m.get_const_interp(m.get_const_decl(i)));
      return "any";
    }
    if (d.sort == Sort::F32 || d.sort == Sort::F64) {
      // A float is its bits (Encoder::floatSemantics): read back as one.
      bool f32 = d.sort == Sort::F32;
      z3::expr v = m.eval(ctx.bv_const(name, f32 ? 32 : 64),
                          /*model_completion=*/true);
      uint64_t bits = 0;
      if (!v.is_numeral_u64(bits))
        return v.to_string();
      // The caller prints it as a float, which needs the front end's
      // formatting.
      return std::to_string(bits);
    }
    z3::expr c = d.sort == Sort::Bool   ? ctx.bool_const(name)
                 : d.sort == Sort::Int  ? ctx.int_const(name)
                 : d.sort == Sort::Real ? ctx.real_const(name)
                                        : ctx.bv_const(name, width);
    z3::expr v = m.eval(c, /*model_completion=*/true);
    if (d.sort == Sort::Bool)
      return v.is_true() ? "true" : "false";
    if (d.sort == Sort::Int)
      return v.get_decimal_string(0);
    if (d.sort == Sort::Real) {
      // A rational as n/d; an irrational root of a nonlinear model as a
      // decimal approximation.
      if (v.is_numeral())
        return Z3_get_numeral_string(ctx, v);
      if (v.is_algebraic())
        return "~" + v.get_decimal_string(6);
      return v.to_string();
    }
    return signedDecimal(v.get_decimal_string(0), width);
  };
  std::vector<std::string> values;
  values.reserve(symbols.size());
  for (const Symbol &d : symbols)
    values.push_back(value(d));
  return values;
}

// The budget of finding floats that are what the model says of them, over
// every query it takes. One float of a linear goal takes a few thousand.
constexpr unsigned kTrueFloatsRlimit = 5000000;

// Whether an assertion applies `f`.
static bool applies(const z3::expr_vector &assertions, const z3::func_decl &f) {
  for (const z3::expr &a : assertions)
    if (llvm::is_contained(symbolsOf(a), f.id()))
      return true;
  return false;
}

// A query knows `to_real x` only by facts about it, such as its order and its
// sign, so a model can give `x` bits that are not the float of the real it
// gives `to_real x`, and those bits can break what the function requires
// (#2548). So each float shown is asked for again as one float, bits and real
// value both: the one nearest the model's real, then the model's bits, then
// the nearest's neighbours. The model the values are read from has every
// float that was found. One that was not has no value to show, and is empty.
std::vector<std::string>
counterexampleValues(z3::solver &solver, const std::vector<Symbol> &symbols,
                     unsigned width, const Options &options,
                     SolverCost &spent) {
  z3::context &ctx = solver.ctx();
  z3::model m = solver.get_model();
  auto floats = [](const Symbol &d) {
    return d.sort == Sort::F32 || d.sort == Sort::F64;
  };
  if (llvm::none_of(symbols, floats))
    return modelValues(ctx, m, symbols, width);

  struct Format {
    unsigned width;
    z3::sort sort;
    z3::func_decl toReal;
    bool used; // the query reads the real value of such a float
  };
  z3::expr_vector assertions = solver.assertions();
  auto format = [&](unsigned w, const char *name) {
    z3::func_decl f = ctx.function(name, ctx.bv_sort(w), ctx.real_sort());
    return Format{w, w == 32 ? ctx.fpa_sort(8, 24) : ctx.fpa_sort(11, 53), f,
                  applies(assertions, f)};
  };
  const Format f32 = format(32, "f32.to_real"), f64 = format(64, "f64.to_real");
  if (!f32.used && !f64.used)
    return modelValues(ctx, m, symbols, width);

  auto checked = [&](Z3_ast a) {
    ctx.check_error();
    return z3::expr(ctx, a).simplify();
  };
  // The exact value of finite bits; nothing for an infinity or a NaN, whose
  // `to_real` is any real.
  auto exact = [&](const Format &f, uint64_t bits) -> std::optional<z3::expr> {
    const uint64_t exponent =
        f.width == 32 ? 0x7f800000u : 0x7ff0000000000000ull;
    if ((bits & exponent) == exponent)
      return std::nullopt;
    z3::expr x =
        checked(Z3_mk_fpa_to_fp_bv(ctx, ctx.bv_val(bits, f.width), f.sort));
    return checked(Z3_mk_fpa_to_real(ctx, x));
  };
  // The bits of the float nearest the real `r`.
  auto nearest = [&](const Format &f, z3::expr r) -> std::optional<uint64_t> {
    if (r.is_algebraic())
      r = r.algebraic_lower(40);
    if (!r.is_numeral())
      return std::nullopt;
    z3::expr even = checked(Z3_mk_fpa_round_nearest_ties_to_even(ctx));
    z3::expr x = checked(Z3_mk_fpa_to_fp_real(ctx, even, r, f.sort));
    uint64_t bits = 0;
    if (!checked(Z3_mk_fpa_to_ieee_bv(ctx, x)).is_numeral_u64(bits))
      return std::nullopt;
    return bits;
  };
  auto named = [&](const Symbol &d, const Format &f) {
    return ctx.bv_const(d.exported.c_str(), f.width);
  };
  // That `x` is the float `bits`.
  auto is = [&](const Format &f, const z3::expr &x, uint64_t bits) {
    z3::expr e = x == ctx.bv_val(bits, f.width);
    if (std::optional<z3::expr> value = exact(f, bits))
      e = e && f.toReal(x) == *value;
    return e;
  };

  // The floats found so far, which `m` has.
  z3::expr_vector found(ctx);
  // Whether the query has a model with those and `more`, which `m` then is.
  auto ask = [&](const z3::expr_vector &more) {
    const unsigned limit = options.rlimit
                               ? std::min(options.rlimit, kTrueFloatsRlimit)
                               : kTrueFloatsRlimit;
    if (spent.rlimit >= limit)
      return false;
    // Z3 failing here only leaves a float out.
    try {
      z3::solver s(ctx);
      z3::params p(ctx);
      p.set("timeout", options.timeoutMs);
      p.set("rlimit", static_cast<unsigned>(limit - spent.rlimit));
      s.set(p);
      for (const z3::expr_vector *list :
           std::initializer_list<const z3::expr_vector *>{&assertions, &found,
                                                          &more})
        for (const z3::expr &e : *list)
          s.add(e);
      SolverCost before = solverCost(s);
      z3::check_result r = s.check();
      SolverCost cost = solverCost(s) - before;
      spent.rlimit += cost.rlimit;
      spent.clauses += cost.clauses;
      if (r != z3::sat)
        return false;
      m = s.get_model();
      return true;
    } catch (const z3::exception &) {
      return false;
    }
  };
  // The bits `m` gives `x`, when they are not the float of its real value.
  auto wrong = [&](const Format &f, const z3::expr &x, uint64_t &bits) -> bool {
    if (!m.eval(x, /*model_completion=*/true).is_numeral_u64(bits))
      return false;
    std::optional<z3::expr> value = exact(f, bits);
    return value && !z3::eq(*value, m.eval(f.toReal(x), true).simplify());
  };

  // All of them at once, which is one query when it works.
  z3::expr_vector all(ctx);
  unsigned wrongs = 0;
  for (const Symbol &d : symbols) {
    const Format &f = d.sort == Sort::F32 ? f32 : f64;
    if (!floats(d) || !f.used)
      continue;
    z3::expr x = named(d, f);
    uint64_t bits = 0;
    if (wrong(f, x, bits)) {
      ++wrongs;
      if (std::optional<uint64_t> n = nearest(f, m.eval(f.toReal(x), true)))
        bits = *n;
    }
    all.push_back(is(f, x, bits));
  }
  if (!wrongs || (wrongs > 1 && ask(all)))
    return modelValues(ctx, m, symbols, width);

  std::vector<bool> lost(symbols.size());
  for (size_t i = 0; i < symbols.size(); ++i) {
    const Format &f = symbols[i].sort == Sort::F32 ? f32 : f64;
    if (!floats(symbols[i]) || !f.used)
      continue;
    z3::expr x = named(symbols[i], f);
    uint64_t bits = 0;
    if (!wrong(f, x, bits)) {
      found.push_back(is(f, x, bits));
      continue;
    }
    llvm::SmallVector<uint64_t> tries;
    std::optional<uint64_t> n = nearest(f, m.eval(f.toReal(x), true));
    if (n)
      tries.push_back(*n);
    tries.push_back(bits);
    // The next float away from 0 and, but for 0 itself, the one before.
    if (n) {
      tries.push_back(*n + 1);
      if (*n << (64 - f.width + 1))
        tries.push_back(*n - 1);
    }
    lost[i] = llvm::none_of(tries, [&](uint64_t b) {
      z3::expr_vector one(ctx);
      one.push_back(is(f, x, b));
      if (!ask(one))
        return false;
      found.push_back(one[0]);
      return true;
    });
  }
  std::vector<std::string> values = modelValues(ctx, m, symbols, width);
  for (size_t i = 0; i < symbols.size(); ++i)
    if (lost[i])
      values[i].clear();
  return values;
}

// What a goal's copy in a theory's model may spend looking for a
// counterexample (ADR 0036) before the axioms decide the goal.
constexpr unsigned kWitnessRlimit = 1000000;

// How many rounds Z3 looks for a model of a goal's axioms.
constexpr unsigned kModelRounds = 16;

void solveInContext(const Goal &job, const Options &given, Verdict &out,
                    Stats &js) {
  Options options = given;
  const unsigned ownRlimit = given.rlimit;
  if (options.budget)
    options.rlimit = options.budget->rlimit(ownRlimit);
  if (!job.encoded) {
    out.proved = false;
    out.method = "the goal could not be encoded";
    return;
  }
  const Query &q = *job.query;
  // The parameters every query of the goal is solved with.
  auto paramsIn = [&](z3::context &c) {
    z3::params p(c);
    p.set("timeout", options.timeoutMs);
    if (options.rlimit)
      p.set("rlimit", options.rlimit);
    // An axiom over a buffer quantifies over arrays, where Z3's search for
    // a model, with its automatic configuration, can run for minutes on a
    // goal that does not hold. Without them, a goal the axioms' instances
    // do not prove fails at once; the proofs are the same.
    if (q.quantifiesBuffers ||
        (job.fallback && job.fallback->quantifiesBuffers)) {
      p.set("auto_config", false);
      p.set("smt.mbqi", false);
    }
    // Z3's search for a model of a theory's axioms goes a round at a time,
    // each adding the instances its last model broke. A proof or a model
    // comes in a few rounds or not at all. Where a sort has no end of
    // values, such as stacks that differ in size, each round finds one more
    // and costs more than the last, and Z3's own bound, 1000, is minutes
    // away (#1732). So is a recursive type, whose values the query tells from
    // its datatype's other terms (Encoder::printOk, #2221).
    if (!q.axioms.empty() || job.fallback ||
        job.script->find(".lent ((x ") != std::string::npos)
      p.set("smt.mbqi.max_iterations", kModelRounds);
    return p;
  };
  // The goal's context: the one the query is read into, or a fresh one
  // for its opaque form (below).
  auto owned = std::make_unique<z3::context>();
  std::optional<z3::solver> made;
  try {
    made.emplace(solverFor(*owned, job.strategy));
  } catch (const std::exception &e) {
    out.proved = false;
    out.method = std::string("the solver strategy is invalid: ") + e.what();
    return;
  }
  made->set(paramsIn(*owned));
  try {
    made->from_string(sharedSizes(*job.script).c_str());
  } catch (const z3::exception &e) {
    out.proved = false;
    out.method = std::string("the solver rejected the query: ") + e.msg();
    return;
  }
  // Arrays the query only passes to spec functions, such as a container's
  // allocators, become opaque values (#1006): the same answers, without
  // Z3 deciding which of them are equal before it can give a model. A
  // query with a strategy of its own is left as its strategy expects, and
  // one with assumptions as its fallback reads it again. Theory axioms do
  // not stop it: the unsat core that names the ones a proof used comes
  // from the query read again (`tracked`), and a concept's laws, which a
  // client of a generic container gets with every goal, quantify over its
  // keys, never over the opaque arrays.
  // The opaque query moves to a context of its own. Z3's search follows
  // the order its terms were made in, so beside the query as read, whose
  // terms it no longer uses, it is a different search: RbLink's put1
  // postcondition's slice took 8M alone and over 32M there (#1564).
  if (job.strategy.empty() && q.assumes.empty()) {
    std::optional<z3::expr_vector> opaque =
        opaqueArrays(*owned, made->assertions());
    if (opaque) {
      auto fresh = std::make_unique<z3::context>();
      z3::expr_vector moved(*fresh);
      for (unsigned i = 0; i < opaque->size(); ++i)
        moved.push_back(
            z3::expr(*fresh, Z3_translate(*owned, (*opaque)[i], *fresh)));
      fresh->check_error();
      // Every term of the old context goes before it does.
      opaque.reset();
      made.reset();
      owned = std::move(fresh);
      made.emplace(*owned);
      made->set(paramsIn(*owned));
      for (const z3::expr &a : moved)
        made->add(a);
      js.opaque = true;
    }
  }
  z3::context &ctx = *owned;
  z3::params p = paramsIn(ctx);
  // What a finished query spent, added to the goal's totals.
  auto charge = [&](SolverCost spent) {
    js.cost += spent.rlimit;
    js.clauses += spent.clauses;
    if (options.budget) {
      options.budget->charge(spent.rlimit);
      options.rlimit = options.budget->rlimit(ownRlimit);
    }
    return spent;
  };
  auto shown = [&](z3::solver &s, const std::vector<Symbol> &symbols,
                   unsigned w) {
    SolverCost spent;
    std::vector<std::string> values =
        counterexampleValues(s, symbols, w, options, spent);
    charge(spent);
    return values;
  };
  // A proof's counts, reported with reportCost: every query the goal took,
  // the attempts that did not prove it included, as an int-blasting try
  // that spends its whole budget before the bit-blaster proves the goal
  // (#1115). The gate and the costly_goal lint read these.
  auto report = [&](SolverCost spent) {
    if (!options.reportCost)
      return;
    out.cost = std::max(spent.rlimit, js.cost);
    out.clauses = std::max(spent.clauses, js.clauses);
  };
  // A cache answer: what the goal cost when it was solved, less what this
  // run has already spent on it (#867).
  auto credit = [&](SolverCost total) {
    js.cachedCost += total.rlimit > js.cost ? total.rlimit - js.cost : 0;
    js.cachedClauses +=
        total.clauses > js.clauses ? total.clauses - js.clauses : 0;
  };
  // What the goal has cost so far, recorded with its cache entry.
  auto spentSoFar = [&] { return SolverCost{js.cost, js.clauses}; };
  z3::solver &full = *made;
  z3::solver sliced = solverFor(ctx, job.strategy);
  sliced.set(p);
  z3::solver *first = &full;
  // A query with theory axioms is solved with each axiom tracked, so the
  // proof's unsat core says which axioms it used (ADR 0036). Only those
  // queries: every other one is solved exactly as before.
  // The query is solved as it is first, since tracking slows the search
  // for a counterexample; only a proof is solved again, tracked, for its
  // core. That second run is the cost of knowing which axioms a goal used,
  // counted apart from the goal's cost (#716): only the wall clock can stop
  // it, so whether it finishes depends on the machine, and a build does not
  // run it unless a report asks for the cores.
  auto used = [&](z3::solver &solved, const Query &query) {
    if (!options.trackAxioms) {
      std::set<std::string> all(query.axioms.begin(), query.axioms.end());
      all.insert(query.assumes.begin(), query.assumes.end());
      return std::vector<std::string>(all.begin(), all.end());
    }
    if (std::unique_ptr<z3::solver> t = tracked(ctx, solved, query, p)) {
      z3::params tp(ctx);
      tp.set("timeout", std::min(options.timeoutMs, kTrackedTimeoutMs));
      t->set(tp);
      SolverCost before = solverCost(*t);
      z3::check_result r = t->check();
      js.tracked = true;
      if (r == z3::unsat) {
        SolverCost spent = solverCost(*t) - before;
        js.trackCost += spent.rlimit;
        js.trackClauses += spent.clauses;
        return coreAxioms(*t);
      }
      // Out of time, not out of rlimit: only the reason says which.
      std::string why = r == z3::unknown ? t->reason_unknown() : "";
      js.trackStopped = why.find("timeout") != std::string::npos ||
                        why.find("canceled") != std::string::npos;
    }
    std::set<std::string> all(query.axioms.begin(), query.axioms.end());
    all.insert(query.assumes.begin(), query.assumes.end());
    return std::vector<std::string>(all.begin(), all.end());
  };
  if (q.axioms.empty() &&
      (options.slice == Options::Slice::On ||
       (options.slice == Options::Slice::Auto && job.autoSlice))) {
    z3::expr_vector as = full.assertions();
    bool dropsDecl = false;
    std::vector<unsigned> keep = sliceOf(as, &dropsDecl);
    bool use =
        options.slice == Options::Slice::On || (job.autoSlice && dropsDecl);
    if (use && keep.size() < as.size()) {
      for (unsigned i : keep)
        sliced.add(as[i]);
      first = &sliced;
      js.sliced = true;
    }
  }
  // Keyed by the whole query, so a goal proved either way is cached.
  std::string key;
  if (options.cache) {
    key =
        goalHash(keyed(*job.script, job.strategy, q.presburgerStage),
                 keyedRlimit(options.cache, options.rlimit), options.signature);
    SolverCost cost, total;
    std::vector<std::string> core;
    // An entry the Presburger stage wrote is for solveStaged, which looks
    // it up before the search; here it would report the goal as Z3's.
    bool byFpl = false;
    if (cacheLookup(options.cache, key, cost, &core, &byFpl, &total) &&
        !byFpl) {
      js.cached = true;
      credit(total);
      out.proved = true;
      out.method = "smt";
      report({std::max(cost.rlimit, total.rlimit),
              std::max(cost.clauses, total.clauses)});
      out.axiomsUsed = core;
      return;
    }
  }
  js.solved = true;
  z3::check_result result = z3::unknown;
  // With a model, the goal is first tried in the model's witness copy of
  // its function (ADR 0036). There everything is concrete, so the solver
  // decides it quickly, and a counterexample there is one to the axioms
  // too, since the model meets them: the goal fails without the queries
  // over the axioms, whose quantifiers can keep a solver looking for a
  // model for a long time. If the witness holds, the axioms decide.
  const Query *answer = &q;
  z3::solver witness = solverFor(ctx, job.strategy);
  z3::solver *last = &full;
  unsigned width = job.width;
  if (job.witness) {
    // It only looks for a counterexample, which it finds quickly or not at
    // all: a goal that holds must not wait for it to give up.
    z3::params wp = paramsIn(ctx);
    wp.set("rlimit", options.rlimit ? std::min(options.rlimit, kWitnessRlimit)
                                    : kWitnessRlimit);
    witness.set(wp);
    try {
      witness.from_string(job.witnessScript->c_str());
      SolverCost before = solverCost(witness);
      z3::check_result w = witness.check();
      charge(solverCost(witness) - before);
      // A witness query that stopped unfolding at the fuel is not
      // complete: its model may give a recursive spec function a value
      // its definition does not, so it is not a counterexample (#188).
      if (w == z3::sat && !job.witness->truncated) {
        answer = job.witness;
        last = &witness;
        result = z3::sat;
        width = job.witnessWidth;
        out.answer = Answer::Witness;
      }
    } catch (const z3::exception &) {
    }
  }
  // Division and multiplication are first replaced by uninterpreted
  // functions, which bit-blast to nothing: a goal that follows from the
  // division facts and the rest of the query alone (a quotient fits its
  // type, a remainder is below the divisor) is proved without encoding a
  // divider or a multiplier, which is costly, and whose cost Z3 does not
  // reproduce exactly from one run to the next. Any function is a model of
  // an uninterpreted one, the real ones included, so unsat here is a
  // proof. Anything else is decided by the exact query below, which also
  // gives every counterexample. The attempt has a small budget of its own.
  if (last != &witness && q.axioms.empty() && q.assumes.empty() &&
      first == &full) {
    std::string abstracted = abstractArithmetic(*job.script, width);
    // In a context of its own, so the exact query's terms, and with them
    // its search, are the same whether or not this ran first.
    if (!abstracted.empty())
      try {
        z3::context actx;
        z3::solver abs = solverFor(actx, job.strategy);
        z3::params ap(actx);
        ap.set("timeout", options.timeoutMs);
        unsigned long long budget = dividesByVariable(*job.script)
                                        ? kAbstractRlimit
                                        : kQuantifiedAbstractRlimit;
        ap.set("rlimit", static_cast<unsigned>(
                             options.rlimit ? std::min<unsigned long long>(
                                                  options.rlimit, budget)
                                            : budget));
        abs.set(ap);
        abs.from_string(abstracted.c_str());
        SolverCost before = solverCost(abs);
        z3::check_result r = abs.check();
        SolverCost spent = charge(solverCost(abs) - before);
        if (r == z3::unsat) {
          out.proved = true;
          out.method = "smt";
          report(spent);
          if (!key.empty() && options.cacheWrites &&
              (options.trackAxioms || out.axiomsUsed.empty())) {
            SolverCost total = spentSoFar();
            cacheStore(options.cache, key, spent, &out.axiomsUsed,
                       /*presburger=*/false, &total);
          }
          return;
        }
      } catch (const z3::exception &) {
      }
  }
  // A quantifier-free nonlinear goal is next given to Z3's int-blasting
  // solver (ADR 0066). Bit-blasting a 68- or 132-bit multiplier is what
  // times out on goals such as `a <= b ==> a * c <= b * c`, while the same
  // goal over integers is decided by nonlinear integer arithmetic in
  // milliseconds. The translation is exact, both ways, so unsat is a proof.
  // On sat or unknown the bit-blaster below decides as before, and gives the
  // counterexample. Goals with a strategy of their own, theory axioms,
  // assumptions or quantifiers are left to the bit-blaster.
  if (last != &witness && options.intBlast && job.strategy.empty() &&
      q.axioms.empty() && q.assumes.empty() && first == &full &&
      canIntBlast(*job.script))
    try {
      // In a context of its own, as for the abstract attempt above.
      z3::context ictx;
      // Ground applications of uninterpreted functions, such as opaque spec
      // functions (ADR 0063), stall int-blasting, so Ackermann's reduction
      // first replaces them with constants and the facts that equal
      // arguments give equal results.
      z3::solver blast =
          (z3::tactic(ictx, "ackermannize_bv") & z3::tactic(ictx, "smt"))
              .mk_solver();
      z3::params ip(ictx);
      ip.set("timeout", options.timeoutMs);
      ip.set("rlimit", static_cast<unsigned>(
                           options.rlimit ? std::min<unsigned long long>(
                                                options.rlimit, kIntBlastRlimit)
                                          : kIntBlastRlimit));
      // 2 is int-blasting; the `smt` tactic is needed, since the default
      // solver for bit-vectors runs the bit-blasting tactic first.
      ip.set("smt.bv.solver", 2u);
      if (q.quantifiesBuffers) {
        ip.set("auto_config", false);
        ip.set("smt.mbqi", false);
      }
      blast.set(ip);
      std::string shifted = shiftsAsProducts(*job.script);
      blast.from_string(shifted.c_str());
      SolverCost before = solverCost(blast);
      z3::check_result r = blast.check();
      SolverCost spent = charge(solverCost(blast) - before);
      // The SMT core's int-blasting can answer sat with a model that breaks
      // the query: a u32 sum beside an `int` spec function over a buffer
      // gave one at once for a true loop invariant, and the bit-blaster
      // below then spent the whole budget (#2537). Such a sat is no
      // counterexample, so the SAT core int-blasts it once more, which
      // proved that goal in milliseconds. A sat whose model holds stays, so
      // other goals cost what they did.
      if (r == z3::sat && !modelHolds(blast)) {
        z3::params sat(ictx);
        sat.set("euf", true);
        sat.set("bv.solver", 2u);
        z3::solver again = (z3::tactic(ictx, "ackermannize_bv") &
                            z3::with(z3::tactic(ictx, "sat"), sat))
                               .mk_solver();
        z3::params limits(ictx);
        limits.set("timeout", options.timeoutMs);
        limits.set("rlimit",
                   static_cast<unsigned>(
                       options.rlimit ? std::min<unsigned long long>(
                                            options.rlimit, kIntBlastRlimit)
                                      : kIntBlastRlimit));
        again.set(limits);
        again.from_string(shifted.c_str());
        SolverCost from = solverCost(again);
        r = again.check();
        SolverCost more = charge(solverCost(again) - from);
        spent.rlimit += more.rlimit;
        spent.clauses += more.clauses;
      }
      if (r == z3::unsat) {
        js.intBlasted = true;
        out.proved = true;
        out.method = "smt";
        report(spent);
        if (!key.empty() && options.cacheWrites &&
            (options.trackAxioms || out.axiomsUsed.empty())) {
          SolverCost total = spentSoFar();
          cacheStore(options.cache, key, spent, &out.axiomsUsed,
                     /*presburger=*/false, &total);
        }
        return;
      }
    } catch (const z3::exception &) {
    }
  // A goal whose only quantifiers are its theory's axioms, and which
  // converts a machine integer to `int` as a theory's `int` spec meets a
  // counter, is next int-blasted with the axioms. The bit-blaster cannot
  // relate `int (n + 1)` to `int n + 1` at 68 bits however small the
  // query: `size (put a) = int (n + 1)` from an axiom `size (put m) =
  // size m + 1` timed out while int-blasting proves it at once (#1402).
  // Only such goals: a query with quantifiers of its own, or with
  // assumptions, stays with the bit-blaster, as canIntBlast says, and the
  // attempt has a small budget, since the axioms' quantifiers can keep it
  // searching. Which axioms the proof used is not tracked here; it lists
  // all of them, which a report reads as at most what it used.
  if (last != &witness && options.intBlast && job.strategy.empty() &&
      !q.axioms.empty() && q.assumes.empty() && first == &full &&
      job.script->find("Real") == std::string::npos)
    if (std::string rest = withoutAxioms(*job.script, q.axioms);
        !rest.empty() && rest.find("(bv2int ") != std::string::npos &&
        canIntBlast(rest))
      try {
        z3::context ictx;
        z3::solver blast = z3::tactic(ictx, "smt").mk_solver();
        z3::params ip(ictx);
        ip.set("timeout", options.timeoutMs);
        ip.set("rlimit",
               static_cast<unsigned>(
                   options.rlimit ? std::min<unsigned long long>(
                                        options.rlimit, kAxiomIntBlastRlimit)
                                  : kAxiomIntBlastRlimit));
        ip.set("smt.bv.solver", 2u);
        if (q.quantifiesBuffers) {
          ip.set("auto_config", false);
          ip.set("smt.mbqi", false);
        }
        blast.set(ip);
        blast.from_string(shiftsAsProducts(*job.script).c_str());
        SolverCost before = solverCost(blast);
        z3::check_result r = blast.check();
        SolverCost spent = charge(solverCost(blast) - before);
        if (r == z3::unsat) {
          js.intBlasted = true;
          out.proved = true;
          out.method = "smt";
          report(spent);
          if (!q.genericProof) {
            std::set<std::string> all(q.axioms.begin(), q.axioms.end());
            out.axiomsUsed.assign(all.begin(), all.end());
          }
          if (!key.empty() && options.cacheWrites && options.trackAxioms) {
            SolverCost total = spentSoFar();
            cacheStore(options.cache, key, spent, &out.axiomsUsed,
                       /*presburger=*/false, &total);
          }
          return;
        }
      } catch (const z3::exception &) {
      }
  // A goal over buffers of slices is next tried without array
  // extensionality, the axiom that two arrays with the same elements are
  // equal. Frames carried across calls, such as a spec of a record that
  // holds slices staying true, never need it, but Z3 instantiates it for
  // every pair of the record's arrays it compares, tens of thousands of
  // times, and runs out of time (#1135). Without the axiom a solver only
  // has fewer facts, so unsat is still a proof; anything else is decided
  // by the full query below, which also gives every counterexample. In a
  // context of its own, as the attempts above, with a budget of its own.
  // A sliced goal is tried too: the slice keeps the extensionality axiom,
  // so a fact the goal does not need, such as a cost counter's value,
  // made the slice drop a declaration and the frame time out (#1416).
  // Where that gives up, Z3's `smt` core alone gets a small turn, with the
  // axiom. The default solver rewrites the query first, and on such a goal it
  // may then take 500 times as long, or not, by its seed or by how many
  // lengths the query declares (#2001): one frame of Pia.Mem.Nodes proves
  // with 3 seeds of 12 there, and with all of them in the core.
  if (last != &witness && nestsArrays(full.assertions())) {
    auto within = [&](unsigned long long budget) {
      return static_cast<unsigned>(
          options.rlimit ? std::min<unsigned long long>(options.rlimit, budget)
                         : budget);
    };
    unsigned long long left = 0;
    for (bool core : {false, true}) {
      if (core && !job.strategy.empty())
        break;
      unsigned rlimit =
          within(core ? kCoreRlimit + left : kNonExtensionalRlimit);
      try {
        z3::context ectx;
        z3::solver weak = core ? z3::solver(ectx, z3::solver::simple())
                               : solverFor(ectx, job.strategy);
        z3::params ep(ectx);
        ep.set("timeout", options.timeoutMs);
        ep.set("rlimit", rlimit);
        if (!core)
          ep.set("smt.array.extensional", false);
        if (q.quantifiesBuffers ||
            (job.fallback && job.fallback->quantifiesBuffers)) {
          ep.set("auto_config", false);
          ep.set("smt.mbqi", false);
        }
        weak.set(ep);
        weak.from_string(sharedSizes(*job.script).c_str());
        SolverCost before = solverCost(weak);
        z3::check_result r = weak.check();
        SolverCost spent = charge(solverCost(weak) - before);
        if (r == z3::unsat) {
          out.proved = true;
          out.method = "smt";
          report(spent);
          if ((!q.axioms.empty() && !q.genericProof) || !q.assumes.empty())
            out.axiomsUsed = used(full, q);
          if (!key.empty() && options.cacheWrites &&
              (options.trackAxioms || out.axiomsUsed.empty())) {
            SolverCost total = spentSoFar();
            cacheStore(options.cache, key, spent, &out.axiomsUsed,
                       /*presburger=*/false, &total);
          }
          return;
        }
        if (r == z3::sat)
          break;
        left = rlimit - std::min<unsigned long long>(rlimit, spent.rlimit);
      } catch (const z3::exception &) {
      }
    }
  }
  // A quantified goal that reads an array at an offset of its bound variable
  // (readsNeighbours) is next int-blasted in Z3's SAT core, whose quantifier
  // solver instantiates over bit-vectors as the SMT core does, and decides
  // the ground instances as integer arithmetic. From `a.[k - 1] <= a.[k]`
  // for every `k` in `1 .. i` and the fact at `i`, the fact at a `j <= i`
  // timed out in the SMT core whatever its budget: the bit-blaster never
  // learns that `j` is `i` from `j <= i` and not `j < i`, where this takes
  // a few milliseconds (#2561). Exact, so unsat is a proof; anything else
  // is decided below. In a context of its own, with a small budget.
  if (last != &witness && first == &full && job.strategy.empty() &&
      options.intBlast && job.script->find("(lambda") == std::string::npos &&
      readsNeighbours(*job.script))
    try {
      z3::context qctx;
      z3::params sat(qctx);
      sat.set("euf", true);
      sat.set("bv.solver", 2u);
      z3::solver quant = z3::with(z3::tactic(qctx, "sat"), sat).mk_solver();
      z3::params limits(qctx);
      limits.set("timeout", options.timeoutMs);
      limits.set("rlimit",
                 static_cast<unsigned>(options.rlimit
                                           ? std::min<unsigned long long>(
                                                 options.rlimit, kSatCoreRlimit)
                                           : kSatCoreRlimit));
      quant.set(limits);
      quant.from_string(shiftsAsProducts(*job.script).c_str());
      SolverCost before = solverCost(quant);
      z3::check_result r = quant.check();
      SolverCost spent = charge(solverCost(quant) - before);
      if (r == z3::unsat) {
        js.intBlasted = true;
        out.proved = true;
        out.method = "smt";
        report(spent);
        if ((!q.axioms.empty() && !q.genericProof) || !q.assumes.empty())
          out.axiomsUsed = used(full, q);
        if (!key.empty() && options.cacheWrites &&
            (options.trackAxioms || out.axiomsUsed.empty())) {
          SolverCost total = spentSoFar();
          cacheStore(options.cache, key, spent, &out.axiomsUsed,
                     /*presburger=*/false, &total);
        }
        return;
      }
    } catch (const z3::exception &) {
    }
  // A quantified goal whose range bounds are successors, `u < e + 1`, is
  // next tried with each such bound's two cases beside it
  // (successorCases). Exact, so unsat is a proof; anything else is decided
  // by the full query below. In a context of its own, as the attempts
  // above, with a budget of its own.
  if (last != &witness && first == &full)
    if (std::string cased = successorCases(*job.script); !cased.empty())
      try {
        z3::context sctx;
        z3::solver split = solverFor(sctx, job.strategy);
        z3::params sp(sctx);
        sp.set("timeout", options.timeoutMs);
        sp.set("rlimit",
               static_cast<unsigned>(options.rlimit
                                         ? std::min<unsigned long long>(
                                               options.rlimit, kSuccessorRlimit)
                                         : kSuccessorRlimit));
        if (q.quantifiesBuffers ||
            (job.fallback && job.fallback->quantifiesBuffers)) {
          sp.set("auto_config", false);
          sp.set("smt.mbqi", false);
        }
        split.set(sp);
        split.from_string(cased.c_str());
        SolverCost before = solverCost(split);
        z3::check_result r = split.check();
        SolverCost spent = charge(solverCost(split) - before);
        if (r == z3::unsat) {
          out.proved = true;
          out.method = "smt";
          report(spent);
          if ((!q.axioms.empty() && !q.genericProof) || !q.assumes.empty())
            out.axiomsUsed = used(full, q);
          if (!key.empty() && options.cacheWrites &&
              (options.trackAxioms || out.axiomsUsed.empty())) {
            SolverCost total = spentSoFar();
            cacheStore(options.cache, key, spent, &out.axiomsUsed,
                       /*presburger=*/false, &total);
          }
          return;
        }
      } catch (const z3::exception &) {
      }
  // A spec called in a quantifier at its variables is defined there only
  // as a hypothesis, and a model refuting a false goal must meet it at
  // every value of them: Z3 searched to the rlimit (#618). The goal is
  // next tried with the spec also defined over its own parameters. Those
  // facts are true, so unsat is a proof, and a model is one of the query
  // too, which is a counterexample when no axiom or `assume` could still
  // rule it out. Anything else is decided by the full query, since the
  // extra quantifier slows some goals that hold.
  // Its model is a counterexample only when nothing else could rule it
  // out, so with axioms, an `assume`, a fallback or a truncated query only
  // its unsat counts; those goals skip it (#2034).
  if (last != &witness && !q.defined.empty() && q.axioms.empty() &&
      q.assumes.empty() && !job.fallback && !q.truncated)
    try {
      z3::context dctx;
      z3::solver defined = solverFor(dctx, job.strategy);
      z3::params dp(dctx);
      dp.set("timeout", options.timeoutMs);
      dp.set("rlimit", static_cast<unsigned>(
                           options.rlimit ? std::min<unsigned long long>(
                                                options.rlimit, kDefinedRlimit)
                                          : kDefinedRlimit));
      if (q.quantifiesBuffers ||
          (job.fallback && job.fallback->quantifiesBuffers)) {
        dp.set("auto_config", false);
        dp.set("smt.mbqi", false);
      }
      defined.set(dp);
      defined.from_string(sharedSizes(q.defined).c_str());
      SolverCost before = solverCost(defined);
      z3::check_result r = defined.check();
      SolverCost spent = charge(solverCost(defined) - before);
      if (r == z3::unsat) {
        out.proved = true;
        out.method = "smt";
        report(spent);
        if ((!q.axioms.empty() && !q.genericProof) || !q.assumes.empty())
          out.axiomsUsed = used(full, q);
        if (!key.empty() && options.cacheWrites &&
            (options.trackAxioms || out.axiomsUsed.empty())) {
          SolverCost total = spentSoFar();
          cacheStore(options.cache, key, spent, &out.axiomsUsed,
                     /*presburger=*/false, &total);
        }
        return;
      }
      if (r == z3::sat && q.axioms.empty() && q.assumes.empty() &&
          !job.fallback && !q.truncated) {
        out.proved = false;
        out.method = "counterexample";
        out.answer = Answer::Goal;
        out.values = shown(defined, q.symbols, job.width);
        return;
      }
    } catch (const z3::exception &) {
    }
  if (last != &witness)
    try {
      // A proof that spent `spent`.
      auto proved = [&](SolverCost spent) {
        out.proved = true;
        out.method = "smt";
        report(spent);
        if ((!q.axioms.empty() && !q.genericProof) || !q.assumes.empty())
          out.axiomsUsed = used(full, q);
        if (!key.empty() && options.cacheWrites &&
            (options.trackAxioms || out.axiomsUsed.empty())) {
          SolverCost total = spentSoFar();
          cacheStore(options.cache, key, spent, &out.axiomsUsed,
                     /*presburger=*/false, &total);
        }
      };
      if (first == &full) {
        SolverCost before = solverCost(full);
        result = full.check();
        SolverCost spent = charge(solverCost(full) - before);
        if (result == z3::unsat) {
          proved(spent);
          return;
        }
      } else {
        // A slice has fewer facts, so it is usually the cheaper query, but
        // not always: the facts it drops can be the ones that keep Z3's
        // search small, and a Safetensors loop invariant's slice ran out of
        // time after 136M where its whole query proves at 17M (#1514). So
        // the two take turns on budgets that grow fourfold, the slice
        // first, until one decides the goal: whichever is cheaper proves
        // it within a rung of its cost, and slicing costs a bounded factor
        // over the whole query rather than the slice's full budget. The
        // first rung is large enough that a slice which is the cheaper
        // query almost always proves on it, as before. The slice may also
        // have dropped an assumption the proof needs, such as a
        // contradictory path condition, and only the whole query gives a
        // counterexample, so once the slice is out of the race (a model,
        // the wall clock, or the top rung) the whole query is decided on
        // the full budget.
        // `undone` is set when the query stopped short of its budget: on
        // the wall clock, or because the solver gave up.
        bool undone = false;
        // A rung below the top is solved in a solver of its own, so each
        // check starts afresh: Z3 solves a second check of one solver
        // incrementally, without the first's preprocessing, and some goals
        // then take many times as long. The top rung is the query's own
        // solver, whose model gives a counterexample.
        auto check = [&](z3::solver &s, unsigned long long budget, bool atTop) {
          std::optional<z3::solver> rung;
          if (!atTop) {
            rung.emplace(solverFor(ctx, job.strategy));
            rung->set(p);
            for (const z3::expr &a : s.assertions())
              rung->add(a);
          }
          z3::solver &t = rung ? *rung : s;
          t.set("rlimit", static_cast<unsigned>(budget));
          SolverCost before = solverCost(t);
          z3::check_result r = t.check();
          SolverCost spent = charge(solverCost(t) - before);
          if (r == z3::unsat)
            proved(spent);
          undone = r == z3::unknown && spent.rlimit < budget;
          return r;
        };
        unsigned long long top =
            options.rlimit ? options.rlimit : kSliceLadderTop;
        // Each query leaves the race on a model, on the wall clock, or when
        // Z3 gives up. When the whole query leaves it on the clock, the
        // slice still gets the full budget, as it always did, and the
        // whole query is decided last, on the full budget too, for the
        // answer the goal reports.
        bool sliceOpen = true, wholeOpen = true;
        for (unsigned long long b = std::min(kSliceRlimit, top);;
             b = std::min(b * 4, top)) {
          bool atTop = b >= top || !wholeOpen;
          unsigned long long budget = atTop ? options.rlimit : b;
          if (sliceOpen) {
            result = check(sliced, budget, atTop);
            if (result == z3::unsat)
              return;
            sliceOpen = result == z3::unknown && !atTop && !undone;
          }
          if (!sliceOpen) {
            atTop = true;
            budget = options.rlimit;
          }
          js.unsliced = true;
          result = check(full, budget, atTop);
          if (result == z3::unsat || result == z3::sat || atTop)
            break;
          if (undone)
            wholeOpen = false;
        }
        if (result == z3::unsat)
          return;
      }
    } catch (const z3::exception &e) {
      out.proved = false;
      out.method = std::string("the solver failed: ") + e.msg();
      return;
    }
  // Not proved with the axioms the relevance closure chose: solve again
  // with every axiom of the theories the goal mentions, and take the
  // counterexample from that run, so a missing axiom never makes one up
  // (ADR 0036, "Fallback on failure").
  z3::solver fallback = solverFor(ctx, job.strategy);
  if (job.fallback && last != &witness) {
    out.fallback = true;
    std::string fkey;
    if (options.cache) {
      fkey = goalHash(keyed(*job.fallbackScript, job.strategy,
                            /*presburgerStage=*/false),
                      keyedRlimit(options.cache, options.rlimit),
                      options.signature);
      SolverCost cost, total;
      std::vector<std::string> core;
      if (cacheLookup(options.cache, fkey, cost, &core, nullptr, &total)) {
        js.cached = true;
        credit(total);
        out.proved = true;
        out.method = "smt";
        report({std::max(cost.rlimit, total.rlimit),
                std::max(cost.clauses, total.clauses)});
        out.axiomsUsed = core;
        return;
      }
    }
    fallback.set(p);
    try {
      fallback.from_string(job.fallbackScript->c_str());
      SolverCost before = solverCost(fallback);
      result = fallback.check();
      SolverCost spent = charge(solverCost(fallback) - before);
      if (result == z3::unsat) {
        out.proved = true;
        out.method = "smt";
        report(spent);
        out.axiomsUsed = used(fallback, *job.fallback);
        if (!fkey.empty() && options.cacheWrites &&
            (options.trackAxioms || out.axiomsUsed.empty())) {
          SolverCost total = spentSoFar();
          cacheStore(options.cache, fkey, spent, &out.axiomsUsed,
                     /*presburger=*/false, &total);
        }
        return;
      }
    } catch (const z3::exception &e) {
      out.proved = false;
      out.method = std::string("the solver failed: ") + e.msg();
      return;
    }
    answer = job.fallback;
    last = &fallback;
    out.answer = Answer::Fallback;
  }
  // The caller says why, from the answer's query: fuel, an opaque
  // function (#188, ADR 0063).
  out.undecided = true;
  // Z3 builds no model of a theory such as Pia.Theory.Assoc, whose models
  // over 132-bit keys are infinite, so a false goal beside its axioms runs
  // to the timeout (#1539). Its counterexample then comes from the query
  // without the theory's axioms, and says so: the goal fails either way,
  // since neither query proved it, and the values show the case it misses
  // with the theory's functions free. As the full query, its arrays are
  // opaque values (#1006).
  // Only a claim, the query's last assertion, that applies none of the
  // theories' functions: it is decided by the program's own values, which
  // the model gives, while one over the theory's functions, such as
  // `time (ticks c n) = time c + n`, would fail only for want of the axioms
  // that were left out.
  if (result == z3::unknown && last != &witness && !q.axioms.empty() &&
      job.strategy.empty() && q.assumes.empty())
    if (std::string rest = withoutAxioms(*job.script, q.axioms); !rest.empty())
      try {
        z3::context nctx;
        z3::params np(nctx);
        np.set("timeout", options.timeoutMs);
        np.set("rlimit",
               static_cast<unsigned>(
                   options.rlimit ? std::min<unsigned long long>(
                                        options.rlimit, kWithoutAxiomsRlimit)
                                  : kWithoutAxiomsRlimit));
        z3::solver bare(nctx);
        bare.set(np);
        bare.from_string(rest.c_str());
        z3::expr_vector as = bare.assertions();
        if (as.empty() || claimAppliesTheory(as, q.axioms))
          throw z3::exception("the claim applies a theory function");
        z3::solver plain(nctx);
        z3::solver *ask = &bare;
        if (std::optional<z3::expr_vector> opaque =
                opaqueArrays(nctx, bare.assertions())) {
          plain.set(np);
          for (unsigned i = 0; i < opaque->size(); ++i)
            plain.add((*opaque)[i]);
          ask = &plain;
        }
        SolverCost before = solverCost(*ask);
        z3::check_result r = ask->check();
        charge(solverCost(*ask) - before);
        if (r == z3::sat) {
          out.proved = false;
          out.method = "counterexample";
          out.answer = Answer::Goal;
          out.withoutAxioms = true;
          out.values = shown(*ask, q.symbols, job.width);
          return;
        }
      } catch (const z3::exception &) {
      }
  if (result == z3::unknown) {
    out.proved = false;
    out.method = "the solver gave up: " + last->reason_unknown();
    return;
  }
  out.proved = false;
  out.method = "counterexample";
  // Reading the model back is the one call into Z3 a goal makes outside a
  // handler of its own. PIA_SOLVER_FAULT=model makes Z3 raise an error
  // here, so tests/verify/solver_failure.pia can show that piac reports it
  // as a failed goal rather than ending.
  static const bool injectFault = [] {
    const char *fault = std::getenv("PIA_SOLVER_FAULT");
    return fault && llvm::StringRef(fault) == "model";
  }();
  if (injectFault) {
    // A Boolean is not a numeral: Z3 rejects it with an error of its own.
    Z3_get_numeral_decimal_string(ctx, ctx.bool_val(true), 0);
    ctx.check_error();
  }
  out.values = shown(*last, answer->symbols, width);
}

// Z3 reports an internal error, such as an assertion of its own that
// fails (#371), as an exception, and so do the calls that read a
// counterexample back from its model. One that escaped a solver thread
// would end piac with no report, so the goal fails with Z3's message.
void solve(const Goal &job, const Options &options, Verdict &out, Stats &js) {
  try {
    solveInContext(job, options, out, js);
  } catch (const z3::exception &e) {
    out.proved = false;
    out.method = std::string("the solver failed: ") + e.msg();
    out.values.clear();
  }
}

// What a goal FPL proved may rest on: any `assume` its query asserts. FPL
// reads no quantified axiom.
std::vector<std::string> fplPremises(const Query &q) {
  std::set<std::string> assumed(q.assumes.begin(), q.assumes.end());
  return std::vector<std::string>(assumed.begin(), assumed.end());
}

// The budget of Z3's attempt at a Presburger problem FPL's search gave up
// on. The cost bounds of #1043 take 15k to 70k.
constexpr unsigned kLinearRlimit = 1000000;

// The budget of the search for the model nearest 0. The false cost
// bounds of #1120 take under 30k; past this, the first model stands.
constexpr unsigned long long kNearestRlimit = 100000;

// Z3's linear integer arithmetic on `problem`: unsat proves the goal, a
// goal FPL translated whole but whose search stopped at a limit (#1043).
// A cost bound summed over several calls clamps each sum, and branching on
// every clamp ran FPL out of checks, while bit-blasting the 132-bit sums
// timed out; Z3's simplex with conflict learning decides them in
// milliseconds. The problem only weakens the goal's query, so unsat is a
// proof; anything else leaves the goal to the query itself. Only a
// problem with a clamp is tried: on others the attempt mostly found the
// same point the search had, and cost more than the proofs it made. On sat,
// `pins` gets the model's value of each declared constant of the query
// the problem names, as SMT-LIB assertions.
z3::check_result solveLinear(const presburger::Problem &problem,
                             const Options &options, SolverCost &spent,
                             std::vector<std::string> &pins) {
  try {
    z3::context ctx;
    z3::solver s = z3::tactic(ctx, "smt").mk_solver();
    z3::params p(ctx);
    p.set("timeout", options.timeoutMs);
    p.set("rlimit", static_cast<unsigned>(
                        options.rlimit ? std::min<unsigned long long>(
                                             options.rlimit, kLinearRlimit)
                                       : kLinearRlimit));
    s.set(p);
    s.from_string(presburger::smtlib(problem).c_str());
    SolverCost before = solverCost(s);
    z3::check_result r = s.check();
    spent = solverCost(s) - before;
    if (r != z3::sat)
      return r;
    // The model nearest 0 makes a counterexample a reader can follow: Z3
    // otherwise picks the extremes of the ranges.
    z3::model m = s.get_model();
    z3::optimize o(ctx);
    z3::params op(ctx);
    op.set("timeout", options.timeoutMs);
    op.set("rlimit", static_cast<unsigned>(kNearestRlimit));
    o.set(op);
    o.from_string(presburger::smtlib(problem).c_str());
    z3::expr size = ctx.int_val(0);
    for (const presburger::Named &d : presburger::named(problem)) {
      z3::expr x = ctx.int_const(("x" + std::to_string(d.column)).c_str());
      size = size + z3::ite(x >= 0, x, -x);
    }
    o.minimize(size);
    if (o.check() == z3::sat)
      m = o.get_model();
    spent = solverCost(s) - before;
    for (const presburger::Named &d : presburger::named(problem)) {
      z3::expr v =
          m.eval(ctx.int_const(("x" + std::to_string(d.column)).c_str()),
                 /*model_completion=*/true);
      std::string digits = v.get_decimal_string(0);
      std::string n;
      if (llvm::StringRef(digits).starts_with("-")) {
        n += "(- ";
        n += digits.substr(1);
        n += ")";
      } else {
        n = digits;
      }
      // FPL reads a bit-vector as its signed value; int2bv takes it
      // modulo 2^w, which is its bits.
      if (d.width) {
        std::string bv = "((_ int2bv ";
        bv += std::to_string(d.width);
        bv += ") ";
        bv += n;
        bv += ")";
        n = std::move(bv);
      }
      pins.push_back("(assert (= " + d.name + " " + n + "))");
    }
    return r;
  } catch (const z3::exception &) {
    return z3::unknown;
  }
}

// The budget of the attempt at a counterexample with a linear model's
// values pinned (#1120). It runs on true goals too, whose stage problem
// has a model that the query does not: those take about 10k, and an
// attempt at the query alone took 20M on each of six goals of
// Pia.Core.Charconv without deciding one, so there is none.
constexpr unsigned long long kCounterexampleRlimit = 2000000;
// The budget of the retry with every axiom, by instantiation alone, that
// follows a counterexample (#1120): as the int-blasting attempt's in
// `solve` (ADR 0066).
constexpr unsigned long long kEveryAxiomRlimit = 5000000;

// Whether a goal whose Presburger problem Z3's linear arithmetic found a
// model of (#1120) is decided with the model's values, which `out` then
// holds. That problem only weakens the query, so its model is a lead, not
// a counterexample: the declared constants are pinned to its values, and
// int-blasting decides the query, which is exact both ways (ADR 0066), so
// its model is a counterexample. It decides the wide saturating sums of a
// cost bound in seconds where the bit-blaster runs out of time.
//
// With theories, a failed goal's counterexample comes from the query with
// every axiom (ADR 0036). Z3 cannot give one there for a theory whose
// models are all infinite, such as Pia.Mem.Blocks, and searches for one
// until the timeout. So that query is given a bounded attempt at a proof
// by instantiation alone, and if it finds none, the counterexample is the
// one that meets the axioms the goal uses, and says so.
// Anything else leaves the goal to `solve`.
bool intBlastCounterexample(const Goal &job,
                            const std::vector<std::string> &pins,
                            const Options &options, Verdict &out, Stats &js) {
  const Query &q = *job.query;
  if (!job.encoded || job.witness || !job.strategy.empty() ||
      !q.assumes.empty())
    return false;
  unsigned rlimit = static_cast<unsigned>(
      options.rlimit
          ? std::min<unsigned long long>(options.rlimit, kCounterexampleRlimit)
          : kCounterexampleRlimit);
  auto charge = [&](z3::solver &s, SolverCost before) {
    SolverCost spent = solverCost(s) - before;
    js.cost += spent.rlimit;
    js.clauses += spent.clauses;
    js.solved = true;
    return spent;
  };
  std::string pinned;
  for (const std::string &pin : pins) {
    // `(assert (= NAME ...`: only a constant this script declares.
    llvm::StringRef name = llvm::StringRef(pin).drop_front(11);
    name = name.take_until([](char c) { return c == ' '; });
    if (job.script->find("(declare-const " + name.str() + " ") !=
        std::string::npos)
      pinned += pin + "\n";
  }
  if (pinned.empty())
    return false;
  // Int-blasting can stall on a query with quantifiers while barely
  // counting resources, so no rlimit stops it (a true goal of
  // tests/std/safetensors_edges.pia ran for minutes), as canIntBlast says;
  // with the constants pinned, the bit-blaster mostly propagates them.
  bool quantified = job.script->find("(forall") != std::string::npos ||
                    job.script->find("(exists") != std::string::npos ||
                    job.script->find("(lambda") != std::string::npos;
  std::vector<std::string> values;
  bool found = false;
  try {
    z3::context ctx;
    z3::solver solver =
        quantified
            ? z3::solver(ctx)
            : (z3::tactic(ctx, "ackermannize_bv") & z3::tactic(ctx, "smt"))
                  .mk_solver();
    z3::params p(ctx);
    p.set("timeout", options.timeoutMs);
    p.set("rlimit", rlimit);
    if (!quantified)
      p.set("smt.bv.solver", 2u);
    if (q.quantifiesBuffers) {
      p.set("auto_config", false);
      p.set("smt.mbqi", false);
    }
    solver.set(p);
    std::string script = *job.script + pinned;
    solver.from_string(
        (quantified ? script : shiftsAsProducts(script)).c_str());
    SolverCost before = solverCost(solver);
    z3::check_result r = solver.check();
    charge(solver, before);
    if (r == z3::sat) {
      SolverCost spent;
      values =
          counterexampleValues(solver, q.symbols, job.width, options, spent);
      js.cost += spent.rlimit;
      js.clauses += spent.clauses;
      found = true;
    }
  } catch (const z3::exception &) {
  }
  if (!found)
    return false;
  bool own = false;
  if (job.fallback) {
    const Query &all = *job.fallback;
    try {
      z3::context ctx;
      z3::solver f = solverFor(ctx, job.strategy);
      z3::params p(ctx);
      p.set("timeout", options.timeoutMs);
      p.set("rlimit", static_cast<unsigned>(std::min<unsigned long long>(
                          rlimit, kEveryAxiomRlimit)));
      p.set("auto_config", false);
      p.set("smt.mbqi", false);
      f.set(p);
      f.from_string(job.fallbackScript->c_str());
      SolverCost before = solverCost(f);
      z3::check_result r = f.check();
      SolverCost spent = charge(f, before);
      if (r == z3::unsat) {
        // Proved with every axiom; which ones it used is not tracked.
        out.proved = true;
        out.method = "smt";
        out.fallback = true;
        if (options.reportCost) {
          out.cost = spent.rlimit;
          out.clauses = spent.clauses;
        }
        std::set<std::string> used(all.axioms.begin(), all.axioms.end());
        out.axiomsUsed.assign(used.begin(), used.end());
        return true;
      }
      own = true;
    } catch (const z3::exception &) {
      return false;
    }
  }
  out.proved = false;
  out.method = "counterexample";
  out.undecided = true;
  out.answer = Answer::Goal;
  out.ownAxioms = own;
  out.values = std::move(values);
  return true;
}

// The Presburger stage, then Z3 (ADR 0020). With --presburger-check, Z3
// solves a goal FPL proved as well, and a counterexample from Z3 fails it:
// the two decision procedures must agree.
// The budget of the lead query of a goal that failed (#1264).
constexpr unsigned long long kLeadRlimit = 5000000;

bool leadCounterexample(const std::string &script,
                        const std::vector<Symbol> &symbols, unsigned width,
                        bool quantifiesBuffers, bool opaqueOk,
                        const Options &options,
                        std::vector<std::string> &values, Stats &js) {
  try {
    z3::context ctx;
    z3::solver solver(ctx);
    z3::params p(ctx);
    p.set("timeout", options.timeoutMs);
    p.set("rlimit", static_cast<unsigned>(options.rlimit
                                              ? std::min<unsigned long long>(
                                                    options.rlimit, kLeadRlimit)
                                              : kLeadRlimit));
    if (quantifiesBuffers) {
      p.set("auto_config", false);
      p.set("smt.mbqi", false);
    }
    solver.set(p);
    solver.from_string(script.c_str());
    // As the goal's own query (solveInContext): a container's allocator
    // arrays as opaque values, or Z3 decides which of them are equal.
    if (opaqueOk)
      if (std::optional<z3::expr_vector> opaque =
              opaqueArrays(ctx, solver.assertions())) {
        z3::solver remade(ctx);
        remade.set(p);
        for (unsigned i = 0; i < opaque->size(); ++i)
          remade.add((*opaque)[i]);
        solver = remade;
      }
    SolverCost before = solverCost(solver);
    z3::check_result r = solver.check();
    SolverCost spent = solverCost(solver) - before;
    js.cost += spent.rlimit;
    js.clauses += spent.clauses;
    if (r != z3::sat)
      return false;
    SolverCost floats;
    values = counterexampleValues(solver, symbols, width, options, floats);
    js.cost += floats.rlimit;
    js.clauses += floats.clauses;
    return true;
  } catch (const z3::exception &) {
    return false;
  }
}

static void solveStages(const Goal &job, const Options &options, Verdict &out,
                        Stats &js);

void solveStaged(const Goal &job, const Options &options, Verdict &out,
                 Stats &js) {
  if (!options.budget) {
    solveStages(job, options, out, js);
    return;
  }
  Options bounded = options;
  bounded.timeoutMs = ~0u;     // none, so Z3 starts no timer thread
  bounded.trackAxioms = false; // tracking is stopped by such a timer
  Budget::Guard guard(options.budget);
  solveStages(job, bounded, out, js);
}

static void solveStages(const Goal &job, const Options &options, Verdict &out,
                        Stats &js) {
  const Query &q = *job.query;
  // A goal whose query asserts an `assume` goes to Z3, whose unsat core
  // says whether the proof rests on it (ADR 0098): FPL would have to
  // report every `assume` it was given.
  if (!q.assumes.empty() && options.trackAxioms) {
    solve(job, options, out, js);
    return;
  }
  // The proof cache first: a goal FPL proved before is proved again
  // without the search, and one Z3 proved goes to Z3's own lookup.
  std::string key;
  if (options.cache && !options.presburgerCheck) {
    key =
        goalHash(keyed(*job.script, job.strategy, q.presburgerStage),
                 keyedRlimit(options.cache, options.rlimit), options.signature);
    SolverCost cost;
    bool byFpl = false;
    if (cacheLookup(options.cache, key, cost, nullptr, &byFpl)) {
      if (!byFpl) {
        solve(job, options, out, js);
        return;
      }
      // The entry records what the stage's linear check cost Z3; a cached
      // goal counts it as a solved one does, so a run that found it in a
      // cache another file filled reports the same cost (#1189).
      js.cached = true;
      js.cachedCost += cost.rlimit;
      js.cachedClauses += cost.clauses;
      out.proved = true;
      out.method = "presburger";
      out.cost = options.reportCost ? cost.rlimit : 0;
      out.axiomsUsed = fplPremises(q);
      return;
    }
  }
  bool proved = q.fpl.kind == presburger::Result::Kind::Proved;
  SolverCost linear;
  std::vector<std::string> pins;
  bool sat = false; // Z3 found a model of the Presburger problem
  if (!proved && q.fplProblem) {
    presburger::Result r = presburger::solve(*q.fplProblem);
    proved = r.kind == presburger::Result::Kind::Proved;
    // A leaf with a rational point, too large to ask for an integer one,
    // also goes to Z3 on a problem with clamps: since the search takes the
    // facts the path leaves one disjunct of without a check (#1070), it
    // reaches such leaves where it used to stop at its limit, and Z3's model
    // is still what pins a counterexample (#1120). A leaf with an integer
    // point does not: Z3 finds the same point, at a cost true goals pay.
    bool open = r.kind == presburger::Result::Kind::Open && r.unasked;
    if (!proved && (r.limited || open) &&
        presburger::hasClamps(*q.fplProblem)) {
      z3::check_result l = solveLinear(*q.fplProblem, options, linear, pins);
      proved = l == z3::unsat;
      sat = l == z3::sat;
    }
    js.cost += linear.rlimit;
    js.clauses += linear.clauses;
    if (options.budget)
      options.budget->charge(linear.rlimit);
  }
  if (!proved) {
    if (sat && intBlastCounterexample(job, pins, options, out, js))
      return;
    solve(job, options, out, js);
    return;
  }
  js.presburger = true;
  if (options.presburgerCheck) {
    solve(job, options, out, js);
    if (!out.proved && out.method == "counterexample") {
      out.method = "Presburger proved it, but Z3 found a counterexample";
      return;
    }
  }
  out.proved = true;
  out.method = "presburger";
  out.cost = options.reportCost ? linear.rlimit : 0;
  out.values.clear();
  out.axiomsUsed = fplPremises(q);
  if (!key.empty() && options.cacheWrites)
    cacheStore(options.cache, key, linear, nullptr, /*presburger=*/true);
}

} // namespace pia::verify::solve
