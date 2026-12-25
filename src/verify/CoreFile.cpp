#include "verify/CoreFile.h"

#include <map>

#include "support/Frame.h"

namespace pia::verify::core {

namespace {
// What starts a core file: a name, a zero and the format.
constexpr std::string_view kMagic{"PIACOR\0\2", 8};
} // namespace

std::string write(const std::vector<Function> &functions) {
  // Every string once, in ascending order of its bytes, and named by its
  // place there, so equal strings have equal numbers.
  std::map<std::string_view, std::uint32_t> strings;
  std::size_t ops = 0, goals = 0;
  for (const Function &f : functions) {
    strings.try_emplace(f.name);
    strings.try_emplace(f.why);
    ops += f.ops.size();
    for (const Op &op : f.ops) {
      strings.try_emplace(op.name);
      strings.try_emplace(op.callee);
      goals += op.goals.size();
      for (const Goal &g : op.goals)
        strings.try_emplace(g.claim);
    }
  }
  std::string out(kMagic);
  frame::putU32(out, strings.size());
  frame::putU32(out, functions.size());
  frame::putU32(out, ops);
  frame::putU32(out, goals);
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
  for (const Function &f : functions) {
    fs.push_back(&f);
    for (const Op &op : f.ops) {
      os.push_back(&op);
      for (const Goal &g : op.goals)
        gs.push_back(&g);
    }
  }
  std::size_t opEnd = 0, goalEnd = 0;
  column(fs, [&](const Function &f) { return strings.at(f.name); });
  column(fs, [](const Function &f) { return std::uint32_t(f.settled); });
  column(fs, [&](const Function &f) { return strings.at(f.why); });
  column(fs, [&](const Function &f) { return opEnd += f.ops.size(); });
  column(os, [&](const Op &op) { return strings.at(op.name); });
  column(os, [](const Op &op) { return op.parent; });
  column(os, [&](const Op &op) { return strings.at(op.callee); });
  column(os, [&](const Op &op) { return goalEnd += op.goals.size(); });
  column(gs, [](const Goal &g) { return g.kind; });
  column(gs, [](const Goal &g) { return g.status; });
  column(gs, [&](const Goal &g) { return strings.at(g.claim); });
  std::size_t textEnd = 0;
  for (const auto &entry : strings)
    frame::putU32(out, textEnd += entry.first.size());
  for (const auto &entry : strings)
    out.append(entry.first);
  return out;
}

} // namespace pia::verify::core
