#include "sign/Sign.h"

#include <cstring>
#include <string>
#include <vector>

#include "gtest/gtest.h"

extern "C" {
#include "Hacl_Ed25519.h"
#include "mldsa_native.h"
}

namespace {

#include "Vectors.inc"

using namespace pia::sign;

std::vector<std::uint8_t> hex(std::string_view text) {
  std::vector<std::uint8_t> out(text.size() / 2);
  EXPECT_TRUE(fromHex(text, out.data(), out.size())) << text;
  return out;
}

std::string bytes(const std::vector<std::uint8_t> &v) {
  return std::string(v.begin(), v.end());
}

SecretKey testKey(std::uint8_t fill) {
  std::uint8_t seed[kSeedBytes];
  std::memset(seed, fill, sizeof seed);
  std::optional<SecretKey> key = SecretKey::fromSeed(seed);
  EXPECT_TRUE(key);
  return *key;
}

const std::uint8_t kZeroRnd[kRandomBytes] = {};

TEST(Sha256, Abc) {
  EXPECT_EQ(sha256Hex("abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
}

// RFC 8032, section 7.1, tests 1 to 3.
TEST(Ed25519, Rfc8032) {
  struct Case {
    const char *sk, *pk, *msg, *sig;
  } cases[] = {
      {"9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
       "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a", "",
       "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
       "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"},
      {"4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
       "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c", "72",
       "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
       "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"},
      {"c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
       "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
       "af82",
       "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
       "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a"},
  };
  for (const Case &c : cases) {
    std::vector<std::uint8_t> sk = hex(c.sk), msg = hex(c.msg), pk(32), sig(64);
    Hacl_Ed25519_secret_to_public(pk.data(), sk.data());
    EXPECT_EQ(toHex(pk.data(), pk.size()), c.pk);
    Hacl_Ed25519_sign(sig.data(), sk.data(), msg.size(), msg.data());
    EXPECT_EQ(toHex(sig.data(), sig.size()), c.sig);
    EXPECT_TRUE(
        Hacl_Ed25519_verify(pk.data(), msg.size(), msg.data(), sig.data()));
    sig[5] ^= 1;
    EXPECT_FALSE(
        Hacl_Ed25519_verify(pk.data(), msg.size(), msg.data(), sig.data()));
  }
}

TEST(MlDsa65, AcvpKeyGen) {
  for (const KeyGenCase &c : kAcvpKeyGen) {
    std::vector<std::uint8_t> seed = hex(c.seed), pk(kMlDsaPublicBytes),
                              sk(kMlDsaSecretBytes);
    ASSERT_EQ(pia_mldsa65_keypair_internal(pk.data(), sk.data(), seed.data()),
              0);
    EXPECT_EQ(sha256Hex(bytes(pk)), c.pkSha256) << "tcId " << c.id;
    EXPECT_EQ(sha256Hex(bytes(sk)), c.skSha256) << "tcId " << c.id;
  }
}

// The external, pure interface with a context string: the mode Pia signs in.
TEST(MlDsa65, AcvpSigVer) {
  for (const SigVerCase &c : kAcvpSigVer) {
    std::vector<std::uint8_t> pk = hex(c.pk), msg = hex(c.message),
                              ctx = hex(c.context), sig = hex(c.signature);
    std::vector<std::uint8_t> pre = {0, static_cast<std::uint8_t>(ctx.size())};
    pre.insert(pre.end(), ctx.begin(), ctx.end());
    int rc = pia_mldsa65_verify_internal(sig.data(), msg.data(), msg.size(),
                                         pre.data(), pre.size(), pk.data(),
                                         /*externalmu=*/0);
    EXPECT_EQ(rc == 0, c.passed) << "tcId " << c.id;
  }
}

TEST(Composite, SignsAndVerifies) {
  SecretKey key = testKey(7);
  std::optional<Signature> sig = key.sign("pia-verdicts", "goal ab proved");
  ASSERT_TRUE(sig);
  EXPECT_TRUE(verify(key.publicKey(), "pia-verdicts", "goal ab proved", *sig));
}

TEST(Composite, BindsStatementKindAndKey) {
  SecretKey key = testKey(7), other = testKey(8);
  Signature sig = *key.sign("pia-verdicts", "goal ab proved", kZeroRnd);
  EXPECT_FALSE(verify(key.publicKey(), "pia-verdicts", "goal ab failed", sig));
  EXPECT_FALSE(verify(key.publicKey(), "pia-manifest", "goal ab proved", sig));
  EXPECT_FALSE(
      verify(other.publicKey(), "pia-verdicts", "goal ab proved", sig));
}

// Every part must verify (ADR 0111, section 10.2): a forger who breaks one
// scheme still cannot pass a signature.
TEST(Composite, EachHalfMustVerify) {
  SecretKey key = testKey(7), other = testKey(8);
  Signature sig = *key.sign("pia-verdicts", "s", kZeroRnd);
  Signature badMlDsa = sig, badEd = sig;
  badMlDsa[100] ^= 1;
  badEd[kMlDsaSignatureBytes + 10] ^= 1;
  EXPECT_FALSE(verify(key.publicKey(), "pia-verdicts", "s", badMlDsa));
  EXPECT_FALSE(verify(key.publicKey(), "pia-verdicts", "s", badEd));
  // An Ed25519 half from another key, beside a genuine ML-DSA half.
  Signature mixed = sig, foreign = *other.sign("pia-verdicts", "s", kZeroRnd);
  std::memcpy(mixed.data() + kMlDsaSignatureBytes,
              foreign.data() + kMlDsaSignatureBytes, kEd25519SignatureBytes);
  EXPECT_FALSE(verify(key.publicKey(), "pia-verdicts", "s", mixed));
}

// ML-DSA signs hedged, so two signatures of one statement differ; both
// verify, and with fixed randomness the signature is fixed.
TEST(Composite, HedgedSigning) {
  SecretKey key = testKey(7);
  Signature a = *key.sign("k", "s"), b = *key.sign("k", "s");
  EXPECT_NE(a, b);
  EXPECT_TRUE(verify(key.publicKey(), "k", "s", a));
  EXPECT_TRUE(verify(key.publicKey(), "k", "s", b));
  EXPECT_EQ(*key.sign("k", "s", kZeroRnd), *key.sign("k", "s", kZeroRnd));
}

TEST(Composite, SignedBytesAreFramed) {
  std::string m = signedBytes("ab", "c");
  std::string expected = std::string("PIASIG2") + std::string("\0\0\0\x0f", 4) +
                         "mldsa65+ed25519" + std::string("\0\0\0\x02", 4) +
                         "ab" + std::string("\0\0\0\x01", 4) + "c";
  EXPECT_EQ(m, expected);
  // Moving a byte between kind and statement changes the bytes signed.
  EXPECT_NE(signedBytes("a", "bc"), m);
}

TEST(Keys, FilesRoundTrip) {
  SecretKey key = testKey(9);
  std::optional<SecretKey> back = SecretKey::read(key.write());
  ASSERT_TRUE(back);
  EXPECT_EQ(back->publicKey(), key.publicKey());

  std::string name;
  std::optional<PublicKey> pub =
      readPublicKey(writePublicKey(key.publicKey(), "builder-test"), &name);
  ASSERT_TRUE(pub);
  EXPECT_EQ(*pub, key.publicKey());
  EXPECT_EQ(name, "builder-test");
  EXPECT_EQ(key.publicKey().id().size(), 64u);
}

TEST(Keys, RejectsWrongIdAndAlgorithm) {
  SecretKey key = testKey(9), other = testKey(10);
  std::string text = writePublicKey(key.publicKey(), "");
  std::string wrongId = text;
  wrongId.replace(wrongId.find("id ") + 3, 64, other.publicKey().id());
  EXPECT_FALSE(readPublicKey(wrongId));
  std::string wrongAlg = text;
  wrongAlg.replace(wrongAlg.find("mldsa65+ed25519"), 15, "ed25519");
  EXPECT_FALSE(readPublicKey(wrongAlg));
  EXPECT_FALSE(SecretKey::read("pia-secret-key 1\nalgorithm mldsa65+ed25519\n"
                               "seed 00\n"));
}

} // namespace

// Sealed files (verdicts, manifests): only the exact statement, sealed as
// that kind by a trusted key, comes back.
TEST(Seal, RoundTripsAndRefusesTampering) {
  SecretKey key = testKey(7), other = testKey(8);
  // The statement may hold any bytes.
  std::string text("PIASEL\0\1 proved \xff", 17);
  std::optional<std::string> sealed = seal("pia-verdict", text, key);
  ASSERT_TRUE(sealed);
  std::vector<PublicKey> trusted{key.publicKey()};
  std::optional<std::string_view> back =
      unseal("pia-verdict", *sealed, trusted);
  ASSERT_TRUE(back);
  EXPECT_EQ(*back, text);
  std::optional<Sealed> parts = readSeal(*sealed);
  ASSERT_TRUE(parts);
  EXPECT_EQ(parts->keyId, key.publicKey().id());

  EXPECT_FALSE(unseal("pia-manifest", *sealed, trusted));
  EXPECT_FALSE(unseal("pia-verdict", *sealed, {other.publicKey()}));
  EXPECT_FALSE(unseal("pia-verdict", *sealed, {}));
  EXPECT_FALSE(unseal("pia-verdict", text, trusted));
  // Another trusted key's seal is fine; the key id picks the key.
  std::optional<std::string> byOther = seal("pia-verdict", text, other);
  ASSERT_TRUE(byOther);
  EXPECT_TRUE(
      unseal("pia-verdict", *byOther, {key.publicKey(), other.publicKey()}));
  EXPECT_FALSE(seal("pia-verdict", "", key));
}

// One encoding: no byte may be changed, dropped or added.
TEST(Seal, HasOneEncoding) {
  SecretKey key = testKey(7);
  std::optional<std::string> sealed = seal("pia-verdict", "proved", key);
  ASSERT_TRUE(sealed);
  std::vector<PublicKey> trusted{key.publicKey()};
  for (std::size_t n = 0; n < sealed->size(); ++n)
    ASSERT_FALSE(readSeal(std::string_view(*sealed).substr(0, n))) << n;
  EXPECT_FALSE(readSeal(*sealed + '\0'));
  // Every byte before the signature, and some of the signature's.
  std::size_t head = sealed->size() - Signature().size();
  for (std::size_t i = 0; i < sealed->size(); i += i < head ? 1 : 97) {
    std::string changed = *sealed;
    changed[i] = static_cast<char>(changed[i] ^ 1);
    ASSERT_FALSE(unseal("pia-verdict", changed, trusted)) << i;
  }
}
