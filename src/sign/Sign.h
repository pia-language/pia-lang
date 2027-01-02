// Composite signatures (ADR 0111, section 10.2): ML-DSA-65 paired with
// Ed25519 over the same signed bytes, valid only when both parts verify, so
// a forger has to break both schemes or both implementations. Builder keys
// sign proof evidence with it (ADR 0115, decision 8); release, library and
// producer keys will sign module statements with it.
//
// The code underneath is proved: mldsa-native for ML-DSA (CBMC), HACL* for
// Ed25519 and SHA-256 (F*). This layer only frames the bytes, keeps the two
// halves of a key and a signature together, and reads and writes key files.
// It depends on nothing else in Pia, so piac, pia-solve and pia-cert can
// all link it.

#ifndef PIA_SIGN_SIGN_H
#define PIA_SIGN_SIGN_H

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace pia::sign {

// The algorithm id, which is inside every signed message, so one half of a
// composite signature cannot be passed off as a signature on its own.
inline constexpr std::string_view kAlgorithm = "mldsa65+ed25519";

inline constexpr std::size_t kMlDsaPublicBytes = 1952;
inline constexpr std::size_t kMlDsaSecretBytes = 4032;
inline constexpr std::size_t kMlDsaSignatureBytes = 3309;
inline constexpr std::size_t kEd25519Bytes = 32;
inline constexpr std::size_t kEd25519SignatureBytes = 64;

inline constexpr std::size_t kPublicKeyBytes =
    kMlDsaPublicBytes + kEd25519Bytes; // 1,984
inline constexpr std::size_t kSignatureBytes =
    kMlDsaSignatureBytes + kEd25519SignatureBytes; // 3,373
// A secret key is kept as the two 32-byte seeds it is derived from.
inline constexpr std::size_t kSeedBytes = 64;
// ML-DSA's signing randomness (FIPS 204's rnd).
inline constexpr std::size_t kRandomBytes = 32;

using Signature = std::array<std::uint8_t, kSignatureBytes>;

// A composite public key: ML-DSA-65's, then Ed25519's.
struct PublicKey {
  std::array<std::uint8_t, kPublicKeyBytes> bytes{};

  // The key id: the SHA-256 of the algorithm id and the key, in lowercase
  // hex (ADR 0111, section 10.2).
  std::string id() const;
  bool operator==(const PublicKey &other) const { return bytes == other.bytes; }
};

// A composite secret key. Its bytes are wiped when it is destroyed.
class SecretKey {
public:
  // The key both seeds derive: ML-DSA-65's KeyGen_internal from the first
  // 32 bytes, Ed25519's from the last 32. Null only if ML-DSA refuses.
  static std::optional<SecretKey>
  fromSeed(const std::uint8_t (&seed)[kSeedBytes]);
  // A new key from the system's random source; null if it has none.
  static std::optional<SecretKey> generate();

  SecretKey(const SecretKey &other);
  SecretKey &operator=(const SecretKey &other);
  ~SecretKey();

  const PublicKey &publicKey() const { return pub; }

  // Signs `statement` as a `kind` (such as "pia-verdicts") with the
  // randomness `rnd` for ML-DSA's hedged signing (FIPS 204's default).
  // Ed25519 is deterministic. Returns null if ML-DSA fails, which it does
  // not for a well-formed key.
  std::optional<Signature> sign(std::string_view kind,
                                std::string_view statement,
                                const std::uint8_t (&rnd)[kRandomBytes]) const;
  // The same, drawing `rnd` from the system's random source.
  std::optional<Signature> sign(std::string_view kind,
                                std::string_view statement) const;

  // The key file `pia-cert keygen` writes: its seeds in hex.
  std::string write() const;
  static std::optional<SecretKey> read(std::string_view text);

private:
  SecretKey() = default;
  std::array<std::uint8_t, kSeedBytes> seed{};
  std::array<std::uint8_t, kMlDsaSecretBytes> mldsa{};
  PublicKey pub;
};

// True only if both halves of `signature` verify under `key` over
// `statement` signed as a `kind`.
bool verify(const PublicKey &key, std::string_view kind,
            std::string_view statement, const Signature &signature);

// The bytes both schemes sign (ADR 0111, section 10.2): "PIASIG2", then the
// algorithm id, `kind` and `statement`, each after its length as four
// big-endian bytes. A kind names what is signed, so a signature over one
// kind never verifies as another.
std::string signedBytes(std::string_view kind, std::string_view statement);

// The Pia root's algorithm until post-quantum tokens ship (ADR 0111, section
// 10.5): Ed25519 alone, since no token on sale holds an ML-DSA key. Only the
// root's certificates use it, and nothing here signs with it: a root's
// secret key is made inside a hardware token and never leaves it.
inline constexpr std::string_view kRootAlgorithm = "ed25519";
using RootKeyBytes = std::array<std::uint8_t, kEd25519Bytes>;
using RootSignature = std::array<std::uint8_t, kEd25519SignatureBytes>;

// The bytes a root signs: signedBytes with kRootAlgorithm's id in them, so
// its signature never stands for half of a composite one.
std::string rootSignedBytes(std::string_view kind, std::string_view statement);
bool verifyRoot(const RootKeyBytes &key, std::string_view kind,
                std::string_view statement, const RootSignature &signature);

// Public key files: `pia-public-key 1`, the algorithm, the key in hex and
// an optional name, one per line.
std::string writePublicKey(const PublicKey &key, std::string_view name);
std::optional<PublicKey> readPublicKey(std::string_view text,
                                       std::string *name = nullptr);

// SHA-256 of `bytes`, in lowercase hex, by HACL*.
std::string sha256Hex(std::string_view bytes);
std::string toHex(const std::uint8_t *bytes, std::size_t size);
// False unless `hex` is exactly `size` bytes of hex digits.
bool fromHex(std::string_view hex, std::uint8_t *out, std::size_t size);

// Fills `out` from the system's random source; false if it cannot.
bool systemRandom(std::uint8_t *out, std::size_t size);

// A sealed file: a statement signed whole, as verdicts and manifests are
// (ADR 0115, decision 8 and amendment 2). "PIASEL" 0 1, then the statement
// and the algorithm id, each after its length as four big-endian bytes, the
// key id's 32 bytes, and the signature after its length, over `statement`
// as a `kind`. Null if signing fails or `statement` is empty.
std::optional<std::string>
seal(std::string_view kind, std::string_view statement, const SecretKey &key);

// A sealed file taken apart, with nothing about it checked but its form:
// `keyId` and `signature` are what the file claims.
struct Sealed {
  std::string_view statement;
  std::string keyId; // in lowercase hex, as PublicKey::id()
  Signature signature;
};
// Null for bytes seal() could not have written.
std::optional<Sealed> readSeal(std::string_view bytes);

// The statement `sealed` carries, if it is sealed as a `kind` by one of
// `trusted`; null for anything else: unsealed, a key not trusted, another
// kind, or a byte changed.
std::optional<std::string_view> unseal(std::string_view kind,
                                       std::string_view sealed,
                                       const std::vector<PublicKey> &trusted);

} // namespace pia::sign

#endif // PIA_SIGN_SIGN_H
