// Verdicts and manifests (GoalFile.h, ADR 0115 amendment 2): what is
// written reads back, and each has one encoding, so a reader takes no other
// bytes.

#include "verify/GoalFile.h"

#include <gtest/gtest.h>

#include "support/Frame.h"

namespace pia::verify::solve {
namespace {

std::string hash(char digit) { return std::string(64, digit); }

VerdictFile verdict() {
  VerdictFile f;
  f.goal = hash('a');
  f.solver = hash('b');
  f.verdict.method = "counterexample";
  f.verdict.cost = 0x123456789abcdefULL;
  f.verdict.clauses = 7;
  f.verdict.axiomsUsed = {"Pool.len", ""};
  f.verdict.answer = Answer::Witness;
  f.verdict.ownAxioms = true;
  f.verdict.values = {"4", std::string("a\0\n", 3)};
  return f;
}
std::string bytesOf(const VerdictFile &f) {
  return writeVerdict(f.verdict, f.solver, f.goal);
}

Manifest manifest() {
  Manifest m;
  m.compiler = hash('c');
  m.solver = hash('b');
  m.options = "rlimit 1\n";
  m.goals["f\t0"] = {hash('1'), {"ax"}, {"p", "q"}, std::nullopt};
  m.goals["g\t0"] = {hash('2'), {}, {}, std::vector<std::string>{}};
  m.goals["\xff"] = {hash('3'), {}, {}, std::vector<std::string>{"all"}};
  return m;
}

// Whatever a reader takes, the writer writes back byte for byte: there is
// no second encoding of anything. Tried on every one-byte change and on
// every file cut short.
template <typename Rewrite>
void expectOneEncoding(const std::string &bytes, Rewrite rewrite) {
  ASSERT_EQ(rewrite(bytes), bytes);
  for (size_t n = 0; n < bytes.size(); ++n)
    EXPECT_FALSE(rewrite(bytes.substr(0, n))) << "cut at " << n;
  EXPECT_FALSE(rewrite(bytes + '\0'));
  for (size_t i = 0; i < bytes.size(); ++i)
    for (int bit = 0; bit < 8; ++bit) {
      std::string changed = bytes;
      changed[i] = static_cast<char>(changed[i] ^ (1 << bit));
      if (std::optional<std::string> again = rewrite(changed)) {
        EXPECT_EQ(*again, changed) << "byte " << i << " bit " << bit;
      }
    }
}

TEST(GoalFile, VerdictReadsBack) {
  std::optional<VerdictFile> f = readVerdict(bytesOf(verdict()));
  ASSERT_TRUE(f);
  EXPECT_EQ(f->goal, hash('a'));
  EXPECT_EQ(f->solver, hash('b'));
  EXPECT_FALSE(f->verdict.proved);
  EXPECT_EQ(f->verdict.method, "counterexample");
  EXPECT_EQ(f->verdict.cost, 0x123456789abcdefULL);
  EXPECT_EQ(f->verdict.clauses, 7u);
  EXPECT_EQ(f->verdict.axiomsUsed, verdict().verdict.axiomsUsed);
  EXPECT_FALSE(f->verdict.fallback);
  EXPECT_EQ(f->verdict.answer, Answer::Witness);
  EXPECT_FALSE(f->verdict.undecided);
  EXPECT_TRUE(f->verdict.ownAxioms);
  EXPECT_FALSE(f->verdict.withoutAxioms);
  EXPECT_EQ(f->verdict.values, verdict().verdict.values);
}

TEST(GoalFile, VerdictHasOneEncoding) {
  expectOneEncoding(bytesOf(verdict()),
                    [](const std::string &b) -> std::optional<std::string> {
                      std::optional<VerdictFile> f = readVerdict(b);
                      return f ? std::optional(bytesOf(*f)) : std::nullopt;
                    });
}

TEST(GoalFile, ManifestReadsBack) {
  std::optional<Manifest> m = readManifest(writeManifest(manifest()));
  ASSERT_TRUE(m);
  EXPECT_EQ(m->compiler, hash('c'));
  EXPECT_EQ(m->solver, hash('b'));
  EXPECT_EQ(m->options, "rlimit 1\n");
  ASSERT_EQ(m->goals.size(), 3u);
  const Manifest::Entry &f = m->goals["f\t0"];
  EXPECT_EQ(f.goal, hash('1'));
  EXPECT_EQ(f.axioms, std::vector<std::string>{"ax"});
  EXPECT_EQ(f.premises, (std::vector<std::string>{"p", "q"}));
  EXPECT_FALSE(f.fallbackAxioms);
  // An empty fallback list is not the same as none.
  EXPECT_TRUE(m->goals["g\t0"].fallbackAxioms);
  EXPECT_EQ(m->goals["\xff"].fallbackAxioms, std::vector<std::string>{"all"});
}

TEST(GoalFile, ManifestHasOneEncoding) {
  expectOneEncoding(writeManifest(manifest()),
                    [](const std::string &b) -> std::optional<std::string> {
                      std::optional<Manifest> m = readManifest(b);
                      return m ? std::optional(writeManifest(*m))
                               : std::nullopt;
                    });
}

// The keys must ascend: neither twice the same nor the other order.
TEST(GoalFile, ManifestKeysAscend) {
  auto two = [](std::string_view first, std::string_view second) {
    Manifest m = manifest();
    m.goals.clear();
    std::string bytes = writeManifest(m);
    bytes.resize(bytes.size() - 4);
    frame::putU32(bytes, 2);
    for (std::string_view key : {first, second}) {
      frame::putField(bytes, key);
      bytes.append(32, '\1');
      frame::putU32(bytes, 0);
      frame::putU32(bytes, 0);
      frame::putFlag(bytes, false);
    }
    return readManifest(bytes).has_value();
  };
  EXPECT_TRUE(two("a", "b"));
  EXPECT_FALSE(two("b", "a"));
  EXPECT_FALSE(two("a", "a"));
  EXPECT_TRUE(two("a", "\x80"));
}

// A list's length is only believed as far as there are bytes for it.
TEST(GoalFile, RefusesHugeCounts) {
  Manifest m = manifest();
  m.goals.clear();
  std::string bytes = writeManifest(m);
  bytes.replace(bytes.size() - 4, 4, "\xff\xff\xff\xff");
  EXPECT_FALSE(readManifest(bytes));
}

TEST(GoalFile, WritesNothingForABadHash) {
  VerdictFile f = verdict();
  f.goal = "not a hash";
  EXPECT_TRUE(bytesOf(f).empty());
  Manifest m = manifest();
  m.goals["f\t0"].goal.clear();
  EXPECT_TRUE(writeManifest(m).empty());
}

} // namespace
} // namespace pia::verify::solve
