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
  f.ops.push_back({"scf.if", 0, "", {}});
  // A constant `a`, `not a`, and a term that no goal reads.
  f.terms.term({"unread", "S", {}});
  std::uint32_t a = f.terms.term({"a", "S", {}});
  std::uint32_t no = f.terms.term({"no", "S", {a}});
  std::uint32_t fact = f.terms.fact({0, a, 2, "ax"});
  EXPECT_EQ(f.terms.term({"a", "S", {}}), a);
  f.ops.push_back({"func.call",
                   1,
                   "g",
                   {{0, 0, "pre", {fact + 1, no + 1}}, {3, 2, "less"}}});
  arrange(f);
  Function g;
  g.name = "g";
  g.settled = Settled::Elsewhere;
  g.why = "pia.import";
  std::string bytes = write({f, g});

  frame::Reader r{bytes};
  EXPECT_TRUE(r.magic(std::string_view("PIACOR\0\3", 8)));
  // Strings in order: "", "S", "a", "ax", "f", "func.call", "g", "less",
  // "no", "pia.import", "pre", "scf.if". Then how many functions,
  // operations, goals, terms, arguments and facts.
  for (std::uint32_t n : {12, 2, 2, 2, 2, 1, 1})
    EXPECT_EQ(r.u32(), n);
  // Column by column. Functions: name, settled, why, where their operations
  // end, where their terms do and where their facts do.
  for (std::uint32_t n : {4, 6, 0, 4, 0, 9, 2, 2, 2, 2, 1, 1})
    EXPECT_EQ(r.u32(), n);
  // Operations: name, parent, callee, where their goals end.
  for (std::uint32_t n : {11, 5, 0, 1, 0, 6, 0, 2})
    EXPECT_EQ(r.u32(), n);
  // Goals: kind, status, claim, last fact, what it asks.
  for (std::uint32_t n : {0, 3, 0, 2, 10, 7, 1, 0, 2, 0})
    EXPECT_EQ(r.u32(), n);
  // Terms: operator, sort, where their arguments end; then the arguments.
  for (std::uint32_t n : {2, 8, 1, 1, 0, 1, 0})
    EXPECT_EQ(r.u32(), n);
  // Facts: the one before, term, operation, axiom.
  for (std::uint32_t n : {0, 0, 2, 3})
    EXPECT_EQ(r.u32(), n);
  // Where each string ends, then their bytes.
  for (std::uint32_t n : {0, 1, 2, 4, 5, 14, 15, 19, 21, 31, 34, 40})
    EXPECT_EQ(r.u32(), n);
  EXPECT_EQ(r.rest, "Saaxffunc.callglessnopia.importprescf.if");
  EXPECT_TRUE(r.ok);
}

TEST(CoreFile, EmptyModule) {
  EXPECT_EQ(write({}), std::string("PIACOR\0\3", 8) + std::string(28, '\0'));
}

} // namespace
} // namespace pia::verify::core
