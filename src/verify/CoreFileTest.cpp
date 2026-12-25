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
  f.ops.push_back({"func.call", 1, "g", {{0, 0, "pre"}, {3, 2, "less"}}});
  Function g;
  g.name = "g";
  g.settled = Settled::Elsewhere;
  g.why = "pia.import";
  std::string bytes = write({f, g});

  frame::Reader r{bytes};
  EXPECT_TRUE(r.magic(std::string_view("PIACOR\0\1", 8)));
  // Strings in order: "", "f", "func.call", "g", "less", "pia.import",
  // "pre", "scf.if".
  for (std::uint32_t n : {8, 2, 2, 2})
    EXPECT_EQ(r.u32(), n);
  // Column by column. Functions: name, settled, why, where their operations
  // end.
  for (std::uint32_t n : {1, 3, 0, 4, 0, 5, 2, 2})
    EXPECT_EQ(r.u32(), n);
  // Operations: name, parent, callee, where their goals end.
  for (std::uint32_t n : {7, 2, 0, 1, 0, 3, 0, 2})
    EXPECT_EQ(r.u32(), n);
  // Goals: kind, status, claim.
  for (std::uint32_t n : {0, 3, 0, 2, 6, 4})
    EXPECT_EQ(r.u32(), n);
  // Where each string ends, then their bytes.
  for (std::uint32_t n : {0, 1, 10, 11, 15, 25, 28, 34})
    EXPECT_EQ(r.u32(), n);
  EXPECT_EQ(r.rest, "ffunc.callglesspia.importprescf.if");
  EXPECT_TRUE(r.ok);
}

TEST(CoreFile, EmptyModule) {
  EXPECT_EQ(write({}), std::string("PIACOR\0\1", 8) + std::string(16, '\0'));
}

} // namespace
} // namespace pia::verify::core
