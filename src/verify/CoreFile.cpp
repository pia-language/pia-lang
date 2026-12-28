#include "verify/CoreFile.h"

#include <map>
#include <optional>

#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"

#include "support/Frame.h"

namespace pia::verify::core {

namespace {
// What starts a core file: a name, a zero and the format.
constexpr std::string_view kMagic{"PIACOR\0\x11", 8};
} // namespace

std::uint32_t Terms::term(Term t) {
  auto [at, fresh] = termAt_.try_emplace(std::move(t), terms_.size());
  if (fresh)
    terms_.push_back(at->first);
  return at->second;
}

std::uint32_t Terms::fact(Fact f) {
  auto [at, fresh] = factAt_.try_emplace(std::move(f), facts_.size());
  if (fresh)
    facts_.push_back(at->first);
  return at->second;
}

namespace {
// Numbers the terms by the order the goals read them, but `first` before the
// others.
void renumber(Function &function, llvm::ArrayRef<std::uint32_t> first) {
  const Terms &from = function.terms;
  Terms to;
  constexpr std::uint32_t kNone = UINT32_MAX;
  std::vector<std::uint32_t> termTo(from.terms().size(), kNone);
  std::vector<std::uint32_t> factTo(from.facts().size(), kNone);
  // With lists of what is left to do: a term may be nested deeper than the
  // stack is, and a goal may have many thousands of facts.
  auto term = [&](std::uint32_t root) {
    std::vector<std::uint32_t> left{root};
    while (!left.empty()) {
      std::uint32_t at = left.back();
      if (termTo[at] != kNone) {
        left.pop_back();
        continue;
      }
      Term t = from.terms()[at];
      bool ready = true;
      for (auto a = t.args.rbegin(); a != t.args.rend(); ++a)
        if (termTo[*a] == kNone) {
          left.push_back(*a);
          ready = false;
        }
      if (!ready)
        continue;
      for (std::uint32_t &a : t.args)
        a = termTo[a];
      termTo[at] = to.term(std::move(t));
      left.pop_back();
    }
    return termTo[root];
  };
  for (std::uint32_t t : first)
    term(t);
  auto facts = [&](std::uint32_t last) {
    std::vector<std::uint32_t> left;
    for (std::uint32_t at = last; at && factTo[at - 1] == kNone;
         at = from.facts()[at - 1].before)
      left.push_back(at - 1);
    for (auto at = left.rbegin(); at != left.rend(); ++at) {
      Fact f = from.facts()[*at];
      if (f.before)
        f.before = factTo[f.before - 1] + 1;
      f.term = term(f.term);
      factTo[*at] = to.fact(std::move(f));
    }
    return last ? factTo[last - 1] + 1 : 0;
  };
  function.contract = facts(function.contract);
  for (Op &op : function.ops) {
    for (Goal &g : op.goals) {
      g.asked.facts = facts(g.asked.facts);
      if (g.asked.asks)
        g.asked.asks = term(g.asked.asks - 1) + 1;
    }
    if (op.loop.term)
      op.loop.term = term(op.loop.term - 1) + 1;
    op.loop.enter = facts(op.loop.enter);
    op.loop.again = facts(op.loop.again);
  }
  // A value's term is said only where a goal reads it.
  for (Code &v : function.values)
    for (std::uint32_t *t : {&v.term, &v.length, &v.inner})
      if (*t)
        *t = termTo[*t - 1] == kNone ? 0 : termTo[*t - 1] + 1;
  function.terms = std::move(to);
}

// How many quantifiers are around the one that binds the variable, or none
// where the term is no variable.
std::optional<unsigned> depthOf(const Term &t) {
  llvm::StringRef op = t.op;
  unsigned depth;
  if (!op.consume_front("bound ") || op.getAsInteger(10, depth))
    return std::nullopt;
  return depth;
}
} // namespace

void arrange(Function &function) {
  renumber(function, {});
  // A variable comes after those of the quantifiers around its own, which is
  // how the checker knows which of two is the inner one.
  std::vector<std::pair<unsigned, std::uint32_t>> variables;
  for (auto [at, t] : llvm::enumerate(function.terms.terms()))
    if (std::optional<unsigned> depth = depthOf(t))
      variables.emplace_back(*depth, at);
  if (llvm::is_sorted(variables))
    return;
  llvm::sort(variables);
  renumber(function, llvm::to_vector(llvm::make_second_range(variables)));
}

std::string write(const std::vector<Function> &functions) {
  // Every string once, in ascending order of its bytes, and named by its
  // place there, so equal strings have equal numbers.
  std::map<std::string_view, std::uint32_t> strings;
  std::size_t ops = 0, goals = 0, terms = 0, args = 0, facts = 0;
  std::size_t operands = 0, values = 0;
  for (const Function &f : functions) {
    strings.try_emplace(f.name);
    strings.try_emplace(f.why);
    ops += f.ops.size();
    terms += f.terms.terms().size();
    facts += f.terms.facts().size();
    values += f.values.size();
    for (const Code &v : f.values)
      strings.try_emplace(v.type);
    for (const Term &t : f.terms.terms()) {
      strings.try_emplace(t.op);
      strings.try_emplace(t.sort);
      args += t.args.size();
    }
    for (const Fact &fact : f.terms.facts())
      strings.try_emplace(fact.axiom);
    for (const Op &op : f.ops) {
      strings.try_emplace(op.name);
      strings.try_emplace(op.callee);
      strings.try_emplace(op.detail);
      goals += op.goals.size();
      operands += op.operands.size();
      for (const Goal &g : op.goals)
        strings.try_emplace(g.claim);
    }
  }
  std::string out(kMagic);
  frame::putU32(out, strings.size());
  frame::putU32(out, functions.size());
  frame::putU32(out, ops);
  frame::putU32(out, goals);
  frame::putU32(out, terms);
  frame::putU32(out, args);
  frame::putU32(out, facts);
  frame::putU32(out, operands);
  frame::putU32(out, values);
  // The tables, column by column, so that a reader finds any entry without
  // reading the ones before it. A row that owns rows of the next table names
  // where they end; they start where those of the row before it ended.
  std::uint32_t next = 0;
  for (auto &[text, index] : strings)
    index = next++;
  auto column = [&](const auto &rows, auto field) {
    for (const auto *row : rows)
      frame::putU32(out, field(*row));
  };
  std::vector<const Function *> fs;
  std::vector<const Op *> os;
  std::vector<const Goal *> gs;
  std::vector<const Term *> ts;
  std::vector<const Fact *> as;
  for (const Function &f : functions) {
    fs.push_back(&f);
    for (const Term &t : f.terms.terms())
      ts.push_back(&t);
    for (const Fact &fact : f.terms.facts())
      as.push_back(&fact);
    for (const Op &op : f.ops) {
      os.push_back(&op);
      for (const Goal &g : op.goals)
        gs.push_back(&g);
    }
  }
  std::size_t opEnd = 0, goalEnd = 0, termEnd = 0, factEnd = 0, argEnd = 0;
  column(fs, [&](const Function &f) { return strings.at(f.name); });
  column(fs, [](const Function &f) { return std::uint32_t(f.settled); });
  column(fs, [&](const Function &f) { return strings.at(f.why); });
  column(fs, [&](const Function &f) { return opEnd += f.ops.size(); });
  column(fs,
         [&](const Function &f) { return termEnd += f.terms.terms().size(); });
  column(fs,
         [&](const Function &f) { return factEnd += f.terms.facts().size(); });
  column(os, [&](const Op &op) { return strings.at(op.name); });
  column(os, [](const Op &op) { return op.parent; });
  column(os, [&](const Op &op) { return strings.at(op.callee); });
  column(os, [&](const Op &op) { return goalEnd += op.goals.size(); });
  column(os, [](const Op &op) { return op.loop.term; });
  column(os, [](const Op &op) { return op.loop.enter; });
  column(os, [](const Op &op) { return op.loop.again; });
  column(gs, [](const Goal &g) { return g.kind; });
  column(gs, [](const Goal &g) { return g.status; });
  column(gs, [&](const Goal &g) { return strings.at(g.claim); });
  column(gs, [](const Goal &g) { return g.asked.facts; });
  column(gs, [](const Goal &g) { return g.asked.asks; });
  column(ts, [&](const Term &t) { return strings.at(t.op); });
  column(ts, [&](const Term &t) { return strings.at(t.sort); });
  column(ts, [&](const Term &t) { return argEnd += t.args.size(); });
  for (const Term *t : ts)
    for (std::uint32_t a : t->args)
      frame::putU32(out, a);
  column(as, [](const Fact &f) { return f.before; });
  column(as, [](const Fact &f) { return f.term; });
  column(as, [](const Fact &f) { return f.from; });
  column(as, [&](const Fact &f) { return strings.at(f.axiom); });
  // The code: what each operation works on and gives.
  std::size_t operandEnd = 0, valueEnd = 0;
  column(fs, [](const Function &f) { return f.params; });
  column(fs, [&](const Function &f) { return valueEnd += f.values.size(); });
  column(fs, [](const Function &f) { return std::uint32_t(f.spec); });
  column(os, [&](const Op &op) { return strings.at(op.detail); });
  column(os, [](const Op &op) { return op.region; });
  column(os, [](const Op &op) { return op.results; });
  column(os, [](const Op &op) { return op.values; });
  column(os, [&](const Op &op) { return operandEnd += op.operands.size(); });
  column(os, [](const Op &op) { return op.writes; });
  column(os, [](const Op &op) { return op.keeps; });
  column(os, [](const Op &op) { return op.keepsToWrite; });
  for (const Op *op : os)
    for (std::uint32_t v : op->operands)
      frame::putU32(out, v);
  for (const Function *f : fs)
    for (const Code &v : f->values)
      frame::putU32(out, strings.at(v.type));
  for (const Function *f : fs)
    for (const Code &v : f->values)
      frame::putU32(out, v.term);
  for (const Function *f : fs)
    for (const Code &v : f->values)
      frame::putU32(out, v.length);
  for (const Function *f : fs)
    for (const Code &v : f->values)
      frame::putU32(out, v.inner);
  std::size_t textEnd = 0;
  for (const auto &entry : strings)
    frame::putU32(out, textEnd += entry.first.size());
  for (const auto &entry : strings)
    out.append(entry.first);
  return out;
}

} // namespace pia::verify::core
