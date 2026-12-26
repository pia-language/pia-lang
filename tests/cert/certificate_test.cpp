#include "cert/Certificate.h"

#include <string>
#include <utility>
#include <vector>

#include "gtest/gtest.h"

using namespace pia::cert;

namespace {

const std::string kHash(64, 'a');

Certificate make(std::string module, unsigned abi = kAbiVersion,
                 std::string target = "arm64-apple-macos") {
  Certificate c;
  c.module = std::move(module);
  c.abi = abi;
  c.target = std::move(target);
  c.prover = "0.0.0+512.9f3c2e1a7b04";
  c.solvers.push_back({"z3", "5.4.1"});
  return c;
}

// A certificate in format `format`, with `body` as its text.
std::string raw(unsigned format, const std::string &body) {
  std::string out = "PIAC";
  for (unsigned v : {format, unsigned(body.size())})
    for (int i = 0; i < 4; ++i)
      out += char((v >> (8 * i)) & 0xff);
  return out + body;
}

TEST(Certificate, Format3RoundTrips) {
  Certificate c = make("Image.Pixels");
  c.provides.push_back({"Image.Pixels.Ops", kHash});
  c.trusted.push_back({"lowering", "matmul", kHash, {"linalg.matmul"}});
  std::string error;
  std::optional<Certificate> d = decode(encode(c), error);
  ASSERT_TRUE(d) << error;
  EXPECT_EQ(d->module, "Image.Pixels");
  EXPECT_EQ(d->abi, kAbiVersion);
  EXPECT_EQ(d->target, "arm64-apple-macos");
  EXPECT_EQ(d->prover, "0.0.0+512.9f3c2e1a7b04");
  ASSERT_EQ(d->solvers.size(), 1u);
  EXPECT_EQ(d->solvers[0].name, "z3");
  EXPECT_EQ(d->solvers[0].version, "5.4.1");
  ASSERT_EQ(d->trusted.size(), 1u);
  EXPECT_EQ(encode(*d), encode(c));
}

TEST(Certificate, Format2ReadsWithNoAbi) {
  std::string error;
  std::optional<Certificate> d =
      decode(raw(2, "module M\nprovides M.I " + kHash + "\n"), error);
  ASSERT_TRUE(d) << error;
  EXPECT_EQ(d->abi, 0u);
  EXPECT_TRUE(d->prover.empty());
}

TEST(Certificate, AbiLinesNeedFormat3) {
  std::string error;
  EXPECT_FALSE(decode(raw(2, "module M\nabi 1 arm64-apple-macos\n"), error));
  EXPECT_FALSE(decode(raw(3, "module M\nabi 0 arm64-apple-macos\n"), error));
  EXPECT_FALSE(decode(raw(3, "module M\nabi x arm64-apple-macos\n"), error));
  EXPECT_FALSE(decode(raw(3, "module M\nprover gcc 1\n"), error));
}

TEST(Certificate, RefinesRoundTrip) {
  // ADR 0102, section 5: what implements a theory's functions.
  Certificate c = make("Stacks");
  c.refines = {{"tally", "Stack.stack", "Stack.push", "put", "goal"},
               {"tally", "Stack.stack", "Stack.top", "peek", "trusted"},
               {"tally", "Stack.stack", "Stack.peak", "", "spec-only"}};
  std::string error;
  std::optional<Certificate> d = decode(encode(c), error);
  ASSERT_TRUE(d) << error;
  ASSERT_EQ(d->refines.size(), 3u);
  EXPECT_EQ(d->refines[0].function, "put");
  EXPECT_EQ(d->refines[1].by, "trusted");
  EXPECT_EQ(d->refines[2].operation, "Stack.peak");
  EXPECT_TRUE(d->refines[2].function.empty());
  EXPECT_EQ(encode(*d), encode(c));
  EXPECT_FALSE(decode(raw(8, "module M\nrefines t S.s S.f f goal\n"), error));
  EXPECT_FALSE(decode(raw(9, "module M\nrefines t S.s S.f - goal\n"), error));
  EXPECT_FALSE(decode(raw(9, "module M\nrefines t S.s S.f f proved\n"), error));
}

TEST(Certificate, TestedRoundTrip) {
  // ADR 0102, sections 6 and 8: what tested the foreign code.
  Certificate c = make("Stacks");
  c.refines = {{"cstack", "Stack.stack", "Stack.push", "c_push", "trusted"}};
  c.tested.emplace();
  c.tested->walks = {{"Stack.push", "c_push", 100, 18446744073709551615ull}};
  c.tested->laws = {{"Stack.push_size", 12}};
  c.tested->prover = "0.3.0";
  c.tested->target = "x86_64-unknown-linux-gnu";
  c.tested->linked = {{"my stack.c", kHash}};
  std::string error;
  std::optional<Certificate> d = decode(encode(c), error);
  ASSERT_TRUE(d) << error;
  ASSERT_TRUE(d->tested);
  ASSERT_EQ(d->tested->walks.size(), 1u);
  EXPECT_EQ(d->tested->walks[0].function, "c_push");
  EXPECT_EQ(d->tested->walks[0].seed, 18446744073709551615ull);
  EXPECT_EQ(d->tested->laws, c.tested->laws);
  EXPECT_EQ(d->tested->target, c.tested->target);
  ASSERT_EQ(d->tested->linked.size(), 1u);
  EXPECT_EQ(d->tested->linked[0].name, "my stack.c");
  EXPECT_EQ(encode(*d), encode(c));

  d = decode(encode(make("Plain")), error);
  ASSERT_TRUE(d) << error;
  EXPECT_FALSE(d->tested);
  EXPECT_FALSE(decode(raw(9, "module M\ntested law S.a 3\n"), error));
  EXPECT_FALSE(decode(raw(10, "module M\ntested walk S.f f 0 1\n"), error));
  EXPECT_FALSE(decode(raw(10, "module M\ntested walk S.f f 1\n"), error));
  EXPECT_FALSE(decode(raw(10, "module M\ntested law S.a 3 x\n"), error));
  EXPECT_FALSE(decode(raw(10, "module M\ntested with abc f.c\n"), error));
  EXPECT_FALSE(decode(raw(10, "module M\ntested on 1 2\n"), error));
}

TEST(Certificate, LeanFactsRoundTrip) {
  // ADR 0061, section 4: a lemma proved in Lean, and a trusted item for a
  // proof by native_decide.
  Certificate c = make("Sums");
  c.lean.push_back({"sum_nonneg",
                    kHash,
                    "Proofs.sum_nonneg",
                    "leanprover/lean4:v4.36.0",
                    {"propext", "Quot.sound"},
                    {}});
  // A theory's model, with the terms it pins (ADR 0102, section 4).
  c.lean.push_back({"dist_of",
                    kHash,
                    "Proofs.dist_of",
                    "leanprover/lean4:v4.36.0",
                    {},
                    {{"rsin", "Real.sin"}, {"live", "fun h b => h b"}}});
  c.trusted.push_back(
      {"native_decide", "six", kHash, {"six._native.native_decide.ax_1_1"}});
  std::string error;
  std::optional<Certificate> d = decode(encode(c), error);
  ASSERT_TRUE(d) << error;
  ASSERT_EQ(d->lean.size(), 2u);
  EXPECT_EQ(d->lean[0].name, "sum_nonneg");
  EXPECT_EQ(d->lean[0].statement, kHash);
  EXPECT_EQ(d->lean[0].theorem, "Proofs.sum_nonneg");
  EXPECT_EQ(d->lean[0].toolchain, "leanprover/lean4:v4.36.0");
  EXPECT_EQ(d->lean[0].axioms,
            (std::vector<std::string>{"propext", "Quot.sound"}));
  EXPECT_TRUE(d->lean[1].axioms.empty());
  EXPECT_TRUE(d->lean[0].pins.empty());
  EXPECT_EQ(d->lean[1].pins, c.lean[1].pins);
  // A pin names the lemma before it, and only format 8 has them.
  const std::string lean = "module M\nproved lean l " + kHash + " T v -\n";
  EXPECT_TRUE(decode(raw(8, lean + "pinned l f Real.sin\n"), error)) << error;
  EXPECT_FALSE(decode(raw(8, lean + "pinned m f Real.sin\n"), error));
  EXPECT_FALSE(decode(raw(8, lean + "pinned l f\n"), error));
  EXPECT_FALSE(decode(raw(7, lean + "pinned l f Real.sin\n"), error));
  ASSERT_EQ(d->trusted.size(), 1u);
  EXPECT_EQ(d->trusted[0].kind, "native_decide");
  EXPECT_EQ(encode(*d), encode(c));
}

TEST(Certificate, LeanLinesNeedFormat3) {
  std::string error;
  std::string line =
      "proved lean l " + kHash + " T leanprover/lean4:v4.36.0 -\n";
  EXPECT_FALSE(decode(raw(2, "module M\n" + line), error));
  EXPECT_TRUE(decode(raw(3, "module M\n" + line), error)) << error;
  EXPECT_FALSE(decode(raw(3, "module M\nproved lean l short T v -\n"), error));
  EXPECT_FALSE(
      decode(raw(3, "module M\nproved lean l " + kHash + " T\n"), error));
}

TEST(Certificate, OptimiserPolicyRoundTrips) {
  // ADR 0098, section 5: the --optimise-from policy, and each trusted fact
  // the optimiser used. A generic instance's name has spaces in it.
  Certificate c = make("Trust");
  c.optimiseFrom = "trusted";
  c.trustedFacts.push_back({"nowrap",
                            "next",
                            26,
                            36,
                            "",
                            {"next/0"},
                            {"the contract of the extern 'small'"}});
  c.trustedFacts.push_back(
      {"apart",
       "sum<i32, 8>",
       3,
       1,
       "dst",
       {"sum<i32, 8>/2", "main/0"},
       {"the contract of the extern 'memcpy'", "the lowering of 'mm'"}});
  c.trustedFacts.push_back({"ends", "f", 1, 1, "", {}, {}});
  std::string error;
  std::optional<Certificate> d = decode(encode(c), error);
  ASSERT_TRUE(d) << error;
  EXPECT_EQ(d->optimiseFrom, "trusted");
  ASSERT_EQ(d->trustedFacts.size(), 3u);
  EXPECT_EQ(d->trustedFacts[0].kind, "nowrap");
  EXPECT_EQ(d->trustedFacts[0].function, "next");
  EXPECT_EQ(d->trustedFacts[0].line, 26u);
  EXPECT_EQ(d->trustedFacts[0].column, 36u);
  EXPECT_TRUE(d->trustedFacts[0].subject.empty());
  EXPECT_EQ(d->trustedFacts[1].function, "sum<i32, 8>");
  EXPECT_EQ(d->trustedFacts[1].subject, "dst");
  EXPECT_EQ(d->trustedFacts[1].goals,
            (std::vector<std::string>{"sum<i32, 8>/2", "main/0"}));
  EXPECT_EQ(d->trustedFacts[0].goals, (std::vector<std::string>{"next/0"}));
  EXPECT_EQ(d->trustedFacts[1].items,
            (std::vector<std::string>{"the contract of the extern 'memcpy'",
                                      "the lowering of 'mm'"}));
  EXPECT_TRUE(d->trustedFacts[2].goals.empty());
  EXPECT_TRUE(d->trustedFacts[2].items.empty());
  EXPECT_EQ(encode(*d), encode(c));
}

TEST(Certificate, OptimiserLinesNeedFormat4) {
  std::string error;
  std::string fact =
      "trusted fact nowrap 3:4 - in f by f/0 rests on the contract "
      "of the extern 'g'\n";
  EXPECT_FALSE(decode(raw(3, "module M\noptimise-from proved\n"), error));
  EXPECT_FALSE(decode(raw(3, "module M\n" + fact), error));
  EXPECT_TRUE(decode(raw(4, "module M\noptimise-from proved\n" + fact), error))
      << error;
  // Only the two policies, once each.
  EXPECT_FALSE(decode(raw(4, "module M\noptimise-from all\n"), error));
  EXPECT_FALSE(
      decode(raw(4, "module M\noptimise-from proved\noptimise-from trusted\n"),
             error));
  // A fact needs a line and column, `in`, a function, its goals and what it
  // rests on.
  EXPECT_FALSE(
      decode(raw(4, "module M\ntrusted fact nowrap 3 - in f by - rests on x\n"),
             error));
  EXPECT_FALSE(decode(
      raw(4, "module M\ntrusted fact nowrap 3:4 - of f by - rests on x\n"),
      error));
  EXPECT_FALSE(
      decode(raw(4, "module M\ntrusted fact nowrap 3:4 - in f\n"), error));
  EXPECT_FALSE(decode(
      raw(4, "module M\ntrusted fact nowrap 3:4 - in f rests on x\n"), error));
  // Older formats read with no policy.
  std::optional<Certificate> old = decode(raw(3, "module M\n"), error);
  ASSERT_TRUE(old) << error;
  EXPECT_TRUE(old->optimiseFrom.empty());
}

TEST(Certificate, UnprovedRoundTrips) {
  Certificate c = make("M");
  c.unproved.push_back({3, 3, "spin", "the loop terminates"});
  // A claim may hold `: `, and a generic instance's name has spaces.
  c.unproved.push_back(
      {9, 14, "sum<i32, 8>", "the lowering of 'mm' meets its contract: x"});
  EXPECT_TRUE(c.allowedUnproved());
  std::string bytes = encode(c);
  EXPECT_NE(bytes.find("\nflags allowed_unproved\n"), std::string::npos);
  EXPECT_NE(bytes.find("\ntrusted unproved 3:3 in spin: the loop terminates\n"),
            std::string::npos);
  std::string error;
  std::optional<Certificate> d = decode(bytes, error);
  ASSERT_TRUE(d) << error;
  ASSERT_EQ(d->unproved.size(), 2u);
  EXPECT_EQ(d->unproved[0].line, 3u);
  EXPECT_EQ(d->unproved[0].column, 3u);
  EXPECT_EQ(d->unproved[0].function, "spin");
  EXPECT_EQ(d->unproved[0].claim, "the loop terminates");
  EXPECT_EQ(d->unproved[1].function, "sum<i32, 8>");
  EXPECT_EQ(d->unproved[1].claim, "the lowering of 'mm' meets its contract: x");
  EXPECT_EQ(encode(*d), bytes);
  // A module with none is not flagged.
  EXPECT_EQ(encode(make("M")).find("allowed_unproved"), std::string::npos);
}

TEST(Certificate, UnprovedLinesNeedFormat5AndTheFlag) {
  std::string error;
  std::string flag = "flags allowed_unproved\n";
  std::string line = "trusted unproved 3:3 in spin: the loop terminates\n";
  EXPECT_TRUE(decode(raw(5, "module M\n" + flag + line), error)) << error;
  EXPECT_FALSE(decode(raw(4, "module M\n" + flag + line), error));
  // The flag and the lines say the same, so neither hides the other.
  EXPECT_FALSE(decode(raw(5, "module M\n" + line), error));
  EXPECT_NE(error.find("not flagged"), std::string::npos) << error;
  EXPECT_FALSE(decode(raw(5, "module M\n" + flag), error));
  EXPECT_FALSE(decode(raw(5, "module M\n" + flag + flag + line), error));
  // A line needs a line and column, `in`, a function and a claim.
  EXPECT_FALSE(decode(
      raw(5, "module M\n" + flag + "trusted unproved 3 in spin: x\n"), error));
  EXPECT_FALSE(
      decode(raw(5, "module M\n" + flag + "trusted unproved 3:3 of spin: x\n"),
             error));
  EXPECT_FALSE(decode(
      raw(5, "module M\n" + flag + "trusted unproved 3:3 in spin\n"), error));
  // Older formats do not say.
  std::optional<Certificate> old = decode(raw(4, "module M\n"), error);
  ASSERT_TRUE(old) << error;
  EXPECT_FALSE(old->allowedUnproved());
}

TEST(Certificate, StacksRoundTrip) {
  Certificate c = make("M");
  c.stacks.push_back({"blend", 96, 512});
  c.stacks.push_back({"walk<i32, 8>", 48, std::nullopt});
  std::string bytes = encode(c);
  EXPECT_NE(bytes.find("\nstack 96 of 512 in blend\n"), std::string::npos);
  EXPECT_NE(bytes.find("\nstack frame 48 in walk<i32, 8>\n"),
            std::string::npos);
  std::string error;
  std::optional<Certificate> d = decode(bytes, error);
  ASSERT_TRUE(d) << error;
  ASSERT_EQ(d->stacks.size(), 2u);
  EXPECT_EQ(d->stacks[0].function, "blend");
  EXPECT_EQ(d->stacks[0].bytes, 96u);
  EXPECT_EQ(d->stacks[0].limit, 512u);
  EXPECT_EQ(d->stacks[1].function, "walk<i32, 8>");
  EXPECT_EQ(d->stacks[1].bytes, 48u);
  EXPECT_FALSE(d->stacks[1].limit);
  EXPECT_EQ(encode(*d), bytes);
}

TEST(Certificate, StackLinesNeedFormat11) {
  std::string error;
  EXPECT_TRUE(decode(raw(11, "module M\nstack 96 of 512 in f\n"), error))
      << error;
  EXPECT_FALSE(decode(raw(10, "module M\nstack 96 of 512 in f\n"), error));
  for (const char *bad :
       {"stack 96 in f", "stack 96 of in f", "stack x of 512 in f",
        "stack 96 of 512 f", "stack 96 of 512 in", "stack frame in f",
        "stack frame -1 in f"})
    EXPECT_FALSE(decode(raw(11, std::string("module M\n") + bad + "\n"), error))
        << bad;
}

TEST(Certificate, LinkNeedsOneAbiAndTarget) {
  EXPECT_TRUE(checkLink({{"a.o", make("A")}, {"b.o", make("B")}}).empty());

  std::vector<std::string> abi =
      checkLink({{"a.o", make("A")}, {"b.o", make("B", kAbiVersion + 1)}});
  ASSERT_EQ(abi.size(), 1u);
  EXPECT_NE(abi[0].find("'b.o' was built for Pia ABI"), std::string::npos);

  std::vector<std::string> target = checkLink(
      {{"a.o", make("A")}, {"b.o", make("B", kAbiVersion, "x86_64-linux")}});
  ASSERT_EQ(target.size(), 1u);
  EXPECT_NE(target[0].find("x86_64-linux"), std::string::npos);
}

TEST(Certificate, LinkRefusesAnOldFormat) {
  std::vector<std::string> problems =
      checkLink({{"a.o", make("A")}, {"old.o", make("Old", 0, "")}});
  ASSERT_EQ(problems.size(), 1u);
  EXPECT_NE(problems[0].find("'old.o' records no Pia ABI version"),
            std::string::npos);
}

TEST(Certificate, ManifestRoundTripsAndKeepsItsSize) {
  Certificate c = make("A");
  c.manifest = std::string(64, 'a');
  std::string pending = encode(c);
  c.manifestChecked = true;
  std::string checked = encode(c);
  // --check-proofs rewrites the line in place.
  EXPECT_EQ(pending.size(), checked.size());
  EXPECT_NE(pending.find(manifestLine(c.manifest, false)), std::string::npos);
  std::string error;
  std::optional<Certificate> back = decode(checked, error);
  ASSERT_TRUE(back) << error;
  EXPECT_EQ(back->manifest, c.manifest);
  EXPECT_TRUE(back->manifestChecked);
  back = decode(pending, error);
  ASSERT_TRUE(back) << error;
  EXPECT_FALSE(back->manifestChecked);
  // Format 6 has no such line, and a hash is 64 hex digits.
  EXPECT_FALSE(
      decode(raw(6, "module M\n" + manifestLine(c.manifest, false)), error));
  EXPECT_FALSE(decode(raw(7, "module M\nmanifest pending abc\n"), error));
  EXPECT_FALSE(
      decode(raw(7, "module M\nmanifest proved " + c.manifest + "\n"), error));
}

TEST(Certificate, SignerRoundTrips) {
  Certificate c = make("A");
  c.manifest = std::string(64, 'a');
  c.signer = kHash;
  std::string error;
  std::optional<Certificate> back = decode(encode(c), error);
  ASSERT_TRUE(back) << error;
  EXPECT_EQ(back->signer, kHash);
  std::string body = "module M\n" + manifestLine(c.manifest, false);
  std::string signer = "signer " + kHash + "\n";
  EXPECT_TRUE(decode(raw(8, body + signer), error)) << error;
  // Format 7 has no such line, it names one key, for a manifest it follows,
  // and an id is 64 lowercase hex digits.
  EXPECT_FALSE(decode(raw(7, body + signer), error));
  EXPECT_FALSE(decode(raw(8, body + signer + signer), error));
  EXPECT_FALSE(decode(raw(8, "module M\n" + signer), error));
  EXPECT_FALSE(decode(raw(8, body + "signer abc\n"), error));
  EXPECT_FALSE(
      decode(raw(8, body + "signer " + std::string(64, 'G') + "\n"), error));
}

TEST(Certificate, LinkRefusesAPendingManifest) {
  Certificate pending = make("B");
  pending.manifest = std::string(64, 'b');
  std::vector<std::string> problems =
      checkLink({{"a.o", make("A")}, {"b.o", pending}});
  ASSERT_EQ(problems.size(), 1u);
  EXPECT_NE(problems[0].find("'b.o' was compiled before its goals were proved"),
            std::string::npos);
  pending.manifestChecked = true;
  EXPECT_TRUE(checkLink({{"a.o", make("A")}, {"b.o", pending}}).empty());
}

} // namespace
