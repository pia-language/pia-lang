// Runs Pia.Crypto's compiled code, through crypto_run.pia: the hashes on
// their standards' examples, the Ed25519 check on RFC 8032's vectors and the
// ML-DSA-65 check on NIST's ACVP vectors, then each beside the proved C that
// Pia signs with, HACL* and mldsa-native, on signatures and on signatures
// with something changed. The proofs say that each function computes what its
// specification says; these say that the specification is the standard.

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <random>
#include <string>
#include <string_view>
#include <vector>

#include "gtest/gtest.h"

#include "sign/Sign.h"

extern "C" {
#include "Hacl_Ed25519.h"
#include "Hacl_Hash_SHA2.h"
#include "mldsa_native.h"

// tests/std/Inputs/crypto_run.pia: a slice is its address and its length.
void crypto_sha256(const std::uint8_t *m, std::uint64_t size, std::uint8_t *d);
void crypto_sha512(const std::uint8_t *m, std::uint64_t size, std::uint64_t cut,
                   std::uint8_t *d);
void crypto_shake128(const std::uint8_t *m, std::uint64_t size,
                     std::uint64_t cut, std::uint8_t *d, std::uint64_t room);
void crypto_shake256(const std::uint8_t *m, std::uint64_t size,
                     std::uint64_t cut, std::uint8_t *d, std::uint64_t room);
bool crypto_ed25519(const std::uint8_t *key, const std::uint8_t *m,
                    std::uint64_t size, std::uint64_t cut,
                    const std::uint8_t *signature);
bool crypto_mldsa65(const std::uint8_t *key, const std::uint8_t *context,
                    std::uint64_t contextSize, const std::uint8_t *m,
                    std::uint64_t size, std::uint64_t cut,
                    const std::uint8_t *signature);
}

namespace {

#include "Vectors.inc"

using Bytes = std::vector<std::uint8_t>;
using Random = std::mt19937_64;

constexpr std::uint64_t kLongestFront = 1024;

Bytes hex(std::string_view text) {
  Bytes out(text.size() / 2);
  EXPECT_TRUE(pia::sign::fromHex(text, out.data(), out.size())) << text;
  return out;
}

Bytes ascii(std::string_view text) { return Bytes(text.begin(), text.end()); }

std::string toHex(const Bytes &b) {
  return pia::sign::toHex(b.data(), b.size());
}

std::uint64_t below(Random &random, std::uint64_t n) { return random() % n; }

Bytes randomBytes(Random &random, std::size_t size) {
  Bytes out(size);
  for (std::uint8_t &b : out)
    b = static_cast<std::uint8_t>(random());
  return out;
}

void flip(Random &random, Bytes &b) {
  if (!b.empty())
    b[below(random, b.size())] ^= 1u << below(random, 8);
}

// Where to cut a message in two.
std::uint64_t cutOf(Random &random, const Bytes &m) {
  return below(random, std::min<std::uint64_t>(m.size(), kLongestFront) + 1);
}

Bytes sha256(const Bytes &m) {
  Bytes d(32);
  crypto_sha256(m.data(), m.size(), d.data());
  return d;
}

Bytes sha512(const Bytes &m, std::uint64_t cut) {
  Bytes d(64);
  crypto_sha512(m.data(), m.size(), cut, d.data());
  return d;
}

// FIPS 180-4's examples: one block, and two.
TEST(CryptoRun, Sha2Examples) {
  EXPECT_EQ(toHex(sha256({})),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  EXPECT_EQ(toHex(sha256(ascii("abc"))),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  EXPECT_EQ(toHex(sha256(ascii(
                "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"))),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
  EXPECT_EQ(toHex(sha512(ascii("abc"), 1)),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
            "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f");
}

// FIPS 202's SHAKEs of the empty message, and bytes 468 to 499 of those of
// "abc", which are three blocks into the output, from OpenSSL.
TEST(CryptoRun, ShakeExamples) {
  Bytes d(32);
  crypto_shake128(nullptr, 0, 0, d.data(), d.size());
  EXPECT_EQ(toHex(d),
            "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26");
  crypto_shake256(nullptr, 0, 0, d.data(), d.size());
  EXPECT_EQ(toHex(d),
            "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f");
  Bytes m = ascii("abc"), more(500);
  crypto_shake128(m.data(), m.size(), 2, more.data(), more.size());
  EXPECT_EQ(toHex(Bytes(more.end() - 32, more.end())),
            "aa3d3b78e3f2061adcdead407085901803ec6f17f0ec650a292198275211a56b");
  crypto_shake256(m.data(), m.size(), 2, more.data(), more.size());
  EXPECT_EQ(toHex(Bytes(more.end() - 32, more.end())),
            "b4d4916f886dd0b6f1a702849440b99d6088e20203aebafa8e9dffa94ed35ef1");
}

// Every length around the ends of a block, cut anywhere, beside HACL*.
TEST(CryptoRun, Sha2MatchesHacl) {
  Random random(1);
  for (std::size_t size = 0; size < 600; ++size) {
    Bytes m = randomBytes(random, size), want256(32), want512(64);
    Hacl_Hash_SHA2_hash_256(want256.data(), m.data(),
                            static_cast<std::uint32_t>(size));
    Hacl_Hash_SHA2_hash_512(want512.data(), m.data(),
                            static_cast<std::uint32_t>(size));
    EXPECT_EQ(sha256(m), want256) << size;
    EXPECT_EQ(sha512(m, cutOf(random, m)), want512) << size;
  }
}

// RFC 8032, section 7.1, tests 1 to 3.
TEST(CryptoRun, Rfc8032) {
  const struct {
    const char *key, *message, *signature;
  } cases[] = {
      {"d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a", "",
       "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
       "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"},
      {"3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c", "72",
       "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
       "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"},
      {"fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
       "af82",
       "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
       "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a"},
  };
  for (const auto &c : cases) {
    Bytes key = hex(c.key), m = hex(c.message), signature = hex(c.signature);
    for (std::uint64_t cut = 0; cut <= m.size(); ++cut)
      EXPECT_TRUE(crypto_ed25519(key.data(), m.data(), m.size(), cut,
                                 signature.data()));
    signature[5] ^= 1;
    EXPECT_FALSE(
        crypto_ed25519(key.data(), m.data(), m.size(), 0, signature.data()));
  }
}

bool haclAccepts(const Bytes &key, const Bytes &m, const Bytes &signature) {
  Bytes k = key, message = m, s = signature; // HACL* takes them writable
  return Hacl_Ed25519_verify(k.data(), static_cast<std::uint32_t>(m.size()),
                             message.data(), s.data());
}

void sameEd25519(const Bytes &key, const Bytes &m, std::uint64_t cut,
                 const Bytes &signature) {
  EXPECT_EQ(
      crypto_ed25519(key.data(), m.data(), m.size(), cut, signature.data()),
      haclAccepts(key, m, signature))
      << toHex(key) << " " << toHex(m) << " " << toHex(signature);
}

TEST(CryptoRun, Ed25519MatchesHacl) {
  Random random(2);
  for (int round = 0; round < 60; ++round) {
    Bytes secret = randomBytes(random, 32), key(32), signature(64);
    Bytes m = randomBytes(random, below(random, 2000));
    Hacl_Ed25519_secret_to_public(key.data(), secret.data());
    Hacl_Ed25519_sign(signature.data(), secret.data(),
                      static_cast<std::uint32_t>(m.size()), m.data());
    std::uint64_t cut = cutOf(random, m);
    EXPECT_TRUE(
        crypto_ed25519(key.data(), m.data(), m.size(), cut, signature.data()));
    Bytes k = key, message = m, s = signature;
    flip(random, k);
    sameEd25519(k, m, cut, signature);
    flip(random, message);
    sameEd25519(key, message, cut, signature);
    flip(random, s);
    sameEd25519(key, m, cut, s);
  }
}

// Points of small order, encodings of numbers past p, and the numbers around
// L, the order of the base point: the cases Ed25519 programs differ on.
TEST(CryptoRun, Ed25519EdgesMatchHacl) {
  const char *points[] = {
      "0100000000000000000000000000000000000000000000000000000000000000",
      "0100000000000000000000000000000000000000000000000000000000000080",
      "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
      "0000000000000000000000000000000000000000000000000000000000000000",
      "0000000000000000000000000000000000000000000000000000000000000080",
      "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05",
      "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
      "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
      "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
      "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
  };
  const char *numbers[] = {
      "0000000000000000000000000000000000000000000000000000000000000000",
      "0800000000000000000000000000000000000000000000000000000000000000",
      "ecd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010",
      "edd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010",
      "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
  };
  for (const char *key : points)
    for (const char *r : points)
      for (const char *s : numbers) {
        Bytes signature = hex(r), half = hex(s);
        signature.insert(signature.end(), half.begin(), half.end());
        sameEd25519(hex(key), ascii("ab"), 1, signature);
      }
}

bool mldsaAccepts(const Bytes &key, const Bytes &context, const Bytes &m,
                  std::uint64_t cut, const Bytes &signature) {
  return crypto_mldsa65(key.data(), context.data(), context.size(), m.data(),
                        m.size(), cut, signature.data());
}

// FIPS 204's prefix of a message signed with a context.
Bytes prefixOf(const Bytes &context) {
  Bytes prefix = {0, static_cast<std::uint8_t>(context.size())};
  prefix.insert(prefix.end(), context.begin(), context.end());
  return prefix;
}

TEST(CryptoRun, AcvpSigVer) {
  Random random(3);
  for (const SigVerCase &c : kAcvpSigVer) {
    Bytes m = hex(c.message);
    EXPECT_EQ(mldsaAccepts(hex(c.pk), hex(c.context), m, cutOf(random, m),
                           hex(c.signature)),
              c.passed)
        << "tcId " << c.id;
  }
}

TEST(CryptoRun, MlDsaMatchesNative) {
  using namespace pia::sign;
  Random random(4);
  for (int round = 0; round < 60; ++round) {
    Bytes key(kMlDsaPublicBytes), secret(kMlDsaSecretBytes),
        signature(kMlDsaSignatureBytes),
        seed = randomBytes(random, 32), rnd = randomBytes(random, kRandomBytes);
    ASSERT_EQ(
        pia_mldsa65_keypair_internal(key.data(), secret.data(), seed.data()),
        0);
    Bytes m = randomBytes(random, below(random, 3000));
    Bytes context = randomBytes(random, below(random, 256));
    Bytes prefix = prefixOf(context);
    ASSERT_EQ(pia_mldsa65_signature_internal(
                  signature.data(), m.data(), m.size(), prefix.data(),
                  prefix.size(), rnd.data(), secret.data(), /*externalmu=*/0),
              0);
    std::uint64_t cut = cutOf(random, m);
    auto same = [&](const Bytes &k, const Bytes &message, const Bytes &s) {
      EXPECT_EQ(mldsaAccepts(k, context, message, cut, s),
                pia_mldsa65_verify_internal(s.data(), message.data(),
                                            message.size(), prefix.data(),
                                            prefix.size(), k.data(),
                                            /*externalmu=*/0) == 0);
    };
    EXPECT_TRUE(mldsaAccepts(key, context, m, cut, signature));
    Bytes k = key, message = m, s = signature, hint = signature;
    flip(random, k);
    same(k, m, signature);
    flip(random, message);
    same(key, message, signature);
    flip(random, s);
    same(key, m, s);
    // The hint's 61 bytes come last, and have rules of their own.
    hint[hint.size() - 1 - below(random, 61)] =
        static_cast<std::uint8_t>(below(random, 60));
    same(key, m, hint);
  }
}

} // namespace
