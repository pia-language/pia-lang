// Pia's hashes and signatures as C functions (ADR 0138, step 3), for coal,
// which is written in Pia and calls them through tools/coal/src/Coal/Sign.pia.
// The contracts there say how long each buffer is.

#include <algorithm>

#include "sign/Sign.h"

extern "C" {
#include "Hacl_Hash_SHA2.h"
}

namespace {
std::string_view view(const std::uint8_t *bytes, std::size_t size) {
  return {reinterpret_cast<const char *>(bytes), size};
}
} // namespace

// The SHA-256 of `bytes`, whose `size` fits in 32 bits, as 32 bytes.
extern "C" void pia_sha256(const std::uint8_t *bytes, std::size_t size,
                           std::uint8_t *digest) {
  // HACL*'s hash takes a mutable input it never writes.
  Hacl_Hash_SHA2_hash_256(digest, const_cast<std::uint8_t *>(bytes),
                          static_cast<std::uint32_t>(size));
}

// 1 if `signature` is `key`'s over `statement` as a `kind`, else 0
// (sign::verify). The key and the signature have their fixed sizes.
extern "C" std::uint8_t
pia_verify(const std::uint8_t *key, const std::uint8_t *kind,
           std::size_t kindSize, const std::uint8_t *statement,
           std::size_t size, const std::uint8_t *signature) {
  pia::sign::PublicKey k;
  std::copy_n(key, k.bytes.size(), k.bytes.begin());
  pia::sign::Signature s;
  std::copy_n(signature, s.size(), s.begin());
  return pia::sign::verify(k, view(kind, kindSize), view(statement, size), s);
}
