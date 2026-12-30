// The core file's bytes (CoreFile.h), field by field: the contract checker
// in Pia reads them by this layout.

#include "verify/CoreFile.h"

#include <gtest/gtest.h>

#include "support/Frame.h"

namespace pia::verify::core {
namespace {

TEST(CoreFile, Layout) {
  Function f;
  f.name = "f";
  f.ops.push_back({"scf.if", 0, "", {}, {}});
  // A constant `a`, `not a`, and a term that no goal reads.
  f.terms.term({"unread", "S", {}});
  std::uint32_t a = f.terms.term({"a", "S", {}});
  std::uint32_t no = f.terms.term({"no", "S", {a}});
  std::uint32_t fact = f.terms.fact({0, a, 2, "ax"});
  EXPECT_EQ(f.terms.term({"a", "S", {}}), a);
  f.ops.push_back({"func.call",
                   1,
                   "g",
                   {no + 1, fact + 1, 0},
                   {{0, 0, "pre", {fact + 1, no + 1}}, {3, 2, "less"}}});
  // `f` has a parameter; its first operation reads that, and has a region
  // with an argument and one result; the second is in there.
  f.values = {
      {"i1", a + 1}, {"u8", 0, a + 1}, {"i1", no + 1}, {"u8", 1, 0, a + 1}};
  f.params = 1;
  f.ops[0].operands = {0};
  f.ops[0].results = 1;
  f.ops[0].values = 3;
  f.ops[1].detail = "d";
  f.ops[1].region = 1;
  f.ops[1].operands = {2, 0};
  f.ops[1].results = 1;
  f.ops[1].values = 4;
  f.ops[1].writes = 2;
  f.ops[1].keeps = 3;
  f.ops[1].keepsToWrite = 1;
  f.spec = true;
  arrange(f);
  Function g;
  g.name = "g";
  g.settled = Settled::Elsewhere;
  g.why = "pia.import";
  std::string bytes = write({f, g});

  frame::Reader r{bytes};
  EXPECT_TRUE(r.magic(std::string_view("PIACOR\0\x11", 8)));
  // Strings in order: "", "S", "a", "ax", "d", "f", "func.call", "g", "i1",
  // "less", "no", "pia.import", "pre", "scf.if", "u8". Then how many
  // functions, operations, goals, terms, arguments, facts, operands and
  // values.
  for (std::uint32_t n : {15, 2, 2, 2, 2, 1, 1, 3, 4})
    EXPECT_EQ(r.u32(), n);
  // Column by column. Functions: name, settled, why, where their operations
  // end, where their terms do and where their facts do.
  for (std::uint32_t n : {5, 7, 0, 4, 0, 11, 2, 2, 2, 2, 1, 1})
    EXPECT_EQ(r.u32(), n);
  // Operations: name, parent, callee, where their goals end, loop, and
  // the last facts before it and at the end of an iteration.
  for (std::uint32_t n : {13, 6, 0, 1, 0, 7, 0, 2, 0, 2, 0, 1, 0, 0})
    EXPECT_EQ(r.u32(), n);
  // Goals: kind, status, claim, last fact, what it asks.
  for (std::uint32_t n : {0, 3, 0, 2, 12, 9, 1, 0, 2, 0})
    EXPECT_EQ(r.u32(), n);
  // Terms: operator, sort, where their arguments end; then the arguments.
  for (std::uint32_t n : {2, 10, 1, 1, 0, 1, 0})
    EXPECT_EQ(r.u32(), n);
  // Facts: the one before, term, operation, axiom.
  for (std::uint32_t n : {0, 0, 2, 3})
    EXPECT_EQ(r.u32(), n);
  // The code. Functions: how many parameters, where their values end, and
  // which are specifications.
  for (std::uint32_t n : {1, 0, 4, 4, 1, 0})
    EXPECT_EQ(r.u32(), n);
  // Operations: attributes, region, results, how many values there are by
  // then, where their operands end, and which of them they may write, may keep
  // and may keep to write; then the operands, the types, and the terms, of
  // which one that no goal reads is left out, the lengths, and what the
  // elements have beside their contents.
  for (std::uint32_t n :
       {0, 4, 0,  1, 1,  1, 3, 4, 1, 3, 0, 2, 0, 3, 0, 1, 0, 2,
        0, 8, 14, 8, 14, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1})
    EXPECT_EQ(r.u32(), n);
  // Where each string ends, then their bytes.
  for (std::uint32_t n : {0, 1, 2, 4, 5, 6, 15, 16, 18, 22, 24, 34, 37, 43, 45})
    EXPECT_EQ(r.u32(), n);
  EXPECT_EQ(r.rest, "Saaxdffunc.callgi1lessnopia.importprescf.ifu8");
  EXPECT_TRUE(r.ok);
}

// A contract keeps its clauses, which no goal reads.
TEST(CoreFile, Contract) {
  Function f;
  f.name = "contract f 68";
  f.settled = Settled::Contract;
  f.why = "f";
  f.terms.term({"unread", "S", {}});
  std::uint32_t a = f.terms.term({"a", "S", {}});
  std::uint32_t before = f.terms.fact({0, a, 0, "requires"});
  f.contract = f.terms.fact({before + 1, a, 0, "ensures"}) + 1;
  arrange(f);
  ASSERT_EQ(f.terms.terms().size(), 1u);
  EXPECT_EQ(f.terms.terms()[0].op, "a");
  ASSERT_EQ(f.terms.facts().size(), 2u);
  EXPECT_EQ(f.terms.facts()[0].axiom, "requires");
  EXPECT_EQ(f.terms.facts()[1].before, 1u);
  EXPECT_EQ(f.contract, 2u);
}

// What a loop does is kept too, and the facts it names, by their new numbers.
TEST(CoreFile, Loop) {
  Function f;
  f.name = "f";
  f.terms.term({"unread", "S", {}});
  std::uint32_t a = f.terms.term({"a", "S", {}});
  std::uint32_t loop = f.terms.term({"loop", "S", {a}});
  f.terms.fact({0, a, 7, "unread"});
  std::uint32_t before = f.terms.fact({0, a, 0, ""});
  std::uint32_t last = f.terms.fact({before + 1, a, 1, ""});
  f.ops.push_back({"scf.while", 0, "", {loop + 1, before + 1, last + 1}, {}});
  arrange(f);
  ASSERT_EQ(f.terms.terms().size(), 2u);
  EXPECT_EQ(f.terms.terms()[1].op, "loop");
  EXPECT_EQ(f.ops[0].loop.term, 2u);
  ASSERT_EQ(f.terms.facts().size(), 2u);
  EXPECT_EQ(f.ops[0].loop.enter, 1u);
  EXPECT_EQ(f.ops[0].loop.again, 2u);
}

TEST(CoreFile, VariablesByDepth) {
  Function f;
  f.name = "f";
  // The inner variable is read before a second outer one, of another sort.
  std::uint32_t x = f.terms.term({"bound 0", "S", {}});
  std::uint32_t y = f.terms.term({"bound 1", "S", {}});
  std::uint32_t z = f.terms.term({"bound 0", "T", {}});
  std::uint32_t all = f.terms.term({"all", "S", {x, y, z}});
  f.ops.push_back({"func.call", 0, "g", {}, {{0, 0, "pre", {0, all + 1}}}});
  arrange(f);
  ASSERT_EQ(f.terms.terms().size(), 4u);
  EXPECT_EQ(f.terms.terms()[0].op, "bound 0");
  EXPECT_EQ(f.terms.terms()[1].sort, "T");
  EXPECT_EQ(f.terms.terms()[2].op, "bound 1");
  EXPECT_EQ(f.terms.terms()[3].args, (std::vector<std::uint32_t>{0, 2, 1}));
  EXPECT_EQ(f.ops[0].goals[0].asked.asks, 4u);
}

TEST(CoreFile, EmptyModule) {
  EXPECT_EQ(write({}), std::string("PIACOR\0\x11", 8) + std::string(36, '\0'));
}

} // namespace
} // namespace pia::verify::core
