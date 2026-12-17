#include "sign/Sign.h"
#include "support/Cat.h"

#include <cstring>
#include <unistd.h>

#if defined(__APPLE__)
#include <sys/random.h>
#endif

extern "C" {
#include "Hacl_Ed25519.h"
#include "Hacl_Hash_SHA2.h"
#include "mldsa_native.h"
}

namespace pia::sign {

namespace {

// ML-DSA signs in its pure mode with the context string "pia" (ADR 0111,
// section 10.2); FIPS 204 prefixes the message with 0, the context's length
// and the context.
constexpr std::uint8_t kContextPrefix[] = {0, 3, 'p', 'i', 'a'};

// Wipes `size` bytes so the compiler cannot drop the stores as dead.
void wipe(void *bytes, std::size_t size) {
  volatile std::uint8_t *p = static_cast<volatile std::uint8_t *>(bytes);
  while (size--)
    *p++ = 0;
}

void appendLength(std::string &out, std::size_t size) {
  std::uint32_t n = static_cast<std::uint32_t>(size);
  out.push_back(static_cast<char>(n >> 24));
  out.push_back(static_cast<char>(n >> 16));
  out.push_back(static_cast<char>(n >> 8));
  out.push_back(static_cast<char>(n));
}

std::uint8_t *bytesOf(std::string &s) {
  return reinterpret_cast<std::uint8_t *>(s.data());
}

// The value of the first `key value` line of a key file; false if none.
bool field(std::string_view text, std::string_view key, std::string_view &out) {
  std::size_t at = 0;
  while (at < text.size()) {
    std::size_t end = text.find('\n', at);
    if (end == std::string_view::npos)
      end = text.size();
    std::string_view line = text.substr(at, end - at);
    if (line.size() > key.size() && line.substr(0, key.size()) == key &&
        line[key.size()] == ' ') {
      out = line.substr(key.size() + 1);
      return true;
    }
    at = end + 1;
  }
  return false;
}

bool startsWith(std::string_view text, std::string_view header) {
  return text.size() > header.size() &&
         text.substr(0, header.size()) == header && text[header.size()] == '\n';
}

} // namespace

std::string toHex(const std::uint8_t *bytes, std::size_t size) {
  static const char digits[] = "0123456789abcdef";
  std::string out;
  out.reserve(size * 2);
  for (std::size_t i = 0; i < size; ++i) {
    out.push_back(digits[bytes[i] >> 4]);
    out.push_back(digits[bytes[i] & 15]);
  }
  return out;
}

bool fromHex(std::string_view hex, std::uint8_t *out, std::size_t size) {
  if (hex.size() != size * 2)
    return false;
  auto digit = [](char c) -> int {
    if (c >= '0' && c <= '9')
      return c - '0';
    if (c >= 'a' && c <= 'f')
      return c - 'a' + 10;
    return -1;
  };
  for (std::size_t i = 0; i < size; ++i) {
    int hi = digit(hex[2 * i]), lo = digit(hex[2 * i + 1]);
    if (hi < 0 || lo < 0)
      return false;
    out[i] = static_cast<std::uint8_t>(hi << 4 | lo);
  }
  return true;
}

std::string sha256Hex(std::string_view bytes) {
  std::string copy(bytes);
  std::uint8_t digest[32];
  Hacl_Hash_SHA2_hash_256(digest, bytesOf(copy),
                          static_cast<std::uint32_t>(copy.size()));
  return toHex(digest, sizeof digest);
}

bool systemRandom(std::uint8_t *out, std::size_t size) {
  // getentropy() serves at most 256 bytes a call, on Linux and macOS alike.
  while (size) {
    std::size_t chunk = size < 256 ? size : 256;
    if (getentropy(out, chunk) != 0)
      return false;
    out += chunk;
    size -= chunk;
  }
  return true;
}

std::string signedBytes(std::string_view kind, std::string_view statement) {
  std::string out = "PIASIG2";
  out.reserve(out.size() + 12 + kAlgorithm.size() + kind.size() +
              statement.size());
  appendLength(out, kAlgorithm.size());
  out.append(kAlgorithm);
  appendLength(out, kind.size());
  out.append(kind);
  appendLength(out, statement.size());
  out.append(statement);
  return out;
}

std::string PublicKey::id() const {
  std::string bytesToHash(kAlgorithm);
  bytesToHash.append(reinterpret_cast<const char *>(bytes.data()),
                     bytes.size());
  return sha256Hex(bytesToHash);
}

std::optional<SecretKey>
SecretKey::fromSeed(const std::uint8_t (&seed)[kSeedBytes]) {
  SecretKey key;
  std::memcpy(key.seed.data(), seed, kSeedBytes);
  if (pia_mldsa65_keypair_internal(key.pub.bytes.data(), key.mldsa.data(),
                                   key.seed.data()) != 0)
    return std::nullopt;
  Hacl_Ed25519_secret_to_public(key.pub.bytes.data() + kMlDsaPublicBytes,
                                key.seed.data() + 32);
  return key;
}

std::optional<SecretKey> SecretKey::generate() {
  std::uint8_t seed[kSeedBytes];
  if (!systemRandom(seed, sizeof seed))
    return std::nullopt;
  std::optional<SecretKey> key = fromSeed(seed);
  wipe(seed, sizeof seed);
  return key;
}

SecretKey::SecretKey(const SecretKey &other) = default;
SecretKey &SecretKey::operator=(const SecretKey &other) = default;

SecretKey::~SecretKey() {
  wipe(seed.data(), seed.size());
  wipe(mldsa.data(), mldsa.size());
}

std::optional<Signature>
SecretKey::sign(std::string_view kind, std::string_view statement,
                const std::uint8_t (&rnd)[kRandomBytes]) const {
  std::string message = signedBytes(kind, statement);
  Signature sig{};
  if (pia_mldsa65_signature_internal(
          sig.data(), bytesOf(message), message.size(), kContextPrefix,
          sizeof kContextPrefix, rnd, mldsa.data(), /*externalmu=*/0) != 0)
    return std::nullopt;
  // HACL*'s signature takes a mutable key it never writes.
  std::array<std::uint8_t, 32> edSeed;
  std::memcpy(edSeed.data(), seed.data() + 32, 32);
  Hacl_Ed25519_sign(sig.data() + kMlDsaSignatureBytes, edSeed.data(),
                    static_cast<std::uint32_t>(message.size()),
                    bytesOf(message));
  wipe(edSeed.data(), edSeed.size());
  return sig;
}

std::optional<Signature> SecretKey::sign(std::string_view kind,
                                         std::string_view statement) const {
  std::uint8_t rnd[kRandomBytes];
  if (!systemRandom(rnd, sizeof rnd))
    return std::nullopt;
  return sign(kind, statement, rnd);
}

bool verify(const PublicKey &key, std::string_view kind,
            std::string_view statement, const Signature &signature) {
  std::string message = signedBytes(kind, statement);
  if (pia_mldsa65_verify_internal(signature.data(), bytesOf(message),
                                  message.size(), kContextPrefix,
                                  sizeof kContextPrefix, key.bytes.data(),
                                  /*externalmu=*/0) != 0)
    return false;
  std::array<std::uint8_t, kEd25519Bytes> ed;
  std::memcpy(ed.data(), key.bytes.data() + kMlDsaPublicBytes, ed.size());
  std::array<std::uint8_t, kEd25519SignatureBytes> edSig;
  std::memcpy(edSig.data(), signature.data() + kMlDsaSignatureBytes,
              edSig.size());
  return Hacl_Ed25519_verify(ed.data(),
                             static_cast<std::uint32_t>(message.size()),
                             bytesOf(message), edSig.data());
}

std::string SecretKey::write() const {
  return cat("pia-secret-key 1\nalgorithm ", std::string(kAlgorithm), "\nseed ",
             toHex(seed.data(), seed.size()), "\nid ", pub.id(), "\n");
}

std::optional<SecretKey> SecretKey::read(std::string_view text) {
  std::string_view alg, hex;
  if (!startsWith(text, "pia-secret-key 1") || !field(text, "algorithm", alg) ||
      alg != kAlgorithm || !field(text, "seed", hex))
    return std::nullopt;
  std::uint8_t seed[kSeedBytes];
  if (!fromHex(hex, seed, sizeof seed))
    return std::nullopt;
  std::optional<SecretKey> key = fromSeed(seed);
  wipe(seed, sizeof seed);
  // A key file that names an id must name its own key's.
  std::string_view id;
  if (key && field(text, "id", id) && id != key->pub.id())
    return std::nullopt;
  return key;
}

std::string writePublicKey(const PublicKey &key, std::string_view name) {
  std::string out =
      cat("pia-public-key 1\nalgorithm ", std::string(kAlgorithm), "\nkey ",
          toHex(key.bytes.data(), key.bytes.size()), "\nid ", key.id(), "\n");
  if (!name.empty())
    out += cat("name ", std::string(name), "\n");
  return out;
}

std::optional<PublicKey> readPublicKey(std::string_view text,
                                       std::string *name) {
  std::string_view alg, hex;
  if (!startsWith(text, "pia-public-key 1") || !field(text, "algorithm", alg) ||
      alg != kAlgorithm || !field(text, "key", hex))
    return std::nullopt;
  PublicKey key;
  if (!fromHex(hex, key.bytes.data(), key.bytes.size()))
    return std::nullopt;
  std::string_view id;
  if (field(text, "id", id) && id != key.id())
    return std::nullopt;
  std::string_view n;
  if (name && field(text, "name", n))
    *name = std::string(n);
  return key;
}

namespace {
constexpr std::string_view kSignedBy = "signed-by ";
constexpr std::string_view kSignatureLine = "signature ";
} // namespace

std::optional<std::string> seal(std::string_view kind, std::string_view text,
                                const SecretKey &key) {
  if (text.empty() || text.back() != '\n')
    return std::nullopt;
  std::optional<Signature> sig = key.sign(kind, text);
  if (!sig)
    return std::nullopt;
  std::string out(text);
  out += kSignedBy;
  out += key.publicKey().id();
  out += "\n";
  out += kSignatureLine;
  out += toHex(sig->data(), sig->size());
  out += "\n";
  return out;
}

std::optional<std::string_view> unseal(std::string_view kind,
                                       std::string_view sealed,
                                       const std::vector<PublicKey> &trusted) {
  // The two lines after the text, found from the end, so the text itself
  // may hold anything.
  if (sealed.size() < 2 || sealed.back() != '\n')
    return std::nullopt;
  size_t sigStart = sealed.rfind('\n', sealed.size() - 2);
  if (sigStart == std::string_view::npos || sigStart == 0)
    return std::nullopt;
  size_t byStart = sealed.rfind('\n', sigStart - 1);
  byStart = byStart == std::string_view::npos ? 0 : byStart + 1;
  ++sigStart;
  std::string_view by = sealed.substr(byStart, sigStart - 1 - byStart);
  std::string_view sigLine =
      sealed.substr(sigStart, sealed.size() - 1 - sigStart);
  if (by.substr(0, kSignedBy.size()) != kSignedBy ||
      sigLine.substr(0, kSignatureLine.size()) != kSignatureLine)
    return std::nullopt;
  by.remove_prefix(kSignedBy.size());
  sigLine.remove_prefix(kSignatureLine.size());
  Signature sig;
  if (!fromHex(sigLine, sig.data(), sig.size()))
    return std::nullopt;
  std::string_view text = sealed.substr(0, byStart);
  for (const PublicKey &key : trusted)
    if (key.id() == by && verify(key, kind, text, sig))
      return text;
  return std::nullopt;
}

} // namespace pia::sign
