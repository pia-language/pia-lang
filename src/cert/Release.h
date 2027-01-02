// Signed releases (ADR 0111, step 3; docs/provenance.md).
//
// Three things are signed, each by a key the one before it vouches for:
//
//   a root        an Ed25519 key made inside a hardware token, whose public
//                 half is compiled in from security/roots/*.pub
//   a certificate a root's statement that a composite release key may sign
//                 the releases of one minor series
//   a release     the release key's statement of which files a release has
//                 for one target, by hash, and what they were built from
//
// A signed release, `piac.release` in a download, carries the last two, so
// it can be checked with nothing but the roots. The same file is the chain
// that a library package ships once beside its signed modules.
//
// This depends on src/sign alone, not on LLVM, so every tool can link it.

#ifndef PIA_CERT_RELEASE_H
#define PIA_CERT_RELEASE_H

#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "sign/Sign.h"

namespace pia::cert {

// What a download calls its signed release, beside piac.
inline constexpr std::string_view kReleaseFileName = "piac.release";

// A root's public key. Its file is text, one fact per line:
//
//   pia-root-key 1
//   algorithm ed25519
//   key <64 hex digits>
//   id <SHA-256 of the algorithm id and the key>
//   name <which token holds it>
struct RootKey {
  sign::RootKeyBytes bytes{};
  std::string name;

  std::string id() const;
};
std::string encode(const RootKey &key);
std::optional<RootKey> decodeRootKey(std::string_view text);
// The Ed25519 key in `pem`, a PEM SubjectPublicKeyInfo, which is how ykman
// and yubico-piv-tool write a token's public key. Null for any other key.
std::optional<sign::RootKeyBytes> rootKeyFromPem(std::string_view pem);

// A root's certificate of a release key. A token is asked to sign only
// certificateStatement, which names the key by its id: the YubiKey signs an
// Ed25519 message whole, in under 3 KB, and a composite key alone is 4 KB
// of hex. Its file, checked in under security/roots/certificates, is that
// statement and then the key, the root and the signature:
//
//   pia-release-key 1
//   series 0.3
//   key <the release key's id>
//   public <the release key, in hex>
//   root <the root's id>
//   signature <128 hex digits>
struct KeyCertificate {
  std::string series; // `<major>.<minor>`
  sign::PublicKey key;
  std::string root;
  sign::RootSignature signature{};
};
inline constexpr std::string_view kCertificateKind = "pia-release-key";
std::string certificateStatement(std::string_view series,
                                 const sign::PublicKey &key);
std::string encode(const KeyCertificate &c);
std::optional<KeyCertificate> decodeCertificate(std::string_view text,
                                                std::string &error);
// Why `c` is not a certificate by one of `roots`; empty if it is.
std::string checkCertificate(const KeyCertificate &c,
                             const std::vector<RootKey> &roots);

// Whether `series` is `<major>.<minor>`, each a decimal with no leading
// zero, and whether `version` is `<series>.<patch>`.
bool isSeries(std::string_view series);
bool inSeries(std::string_view version, std::string_view series);

// What a release says of its files for one target, in this order, with no
// timestamp or path, so that two builds of a commit give the same bytes up
// to `reproduced`:
//
//   pia-release 1
//   version 0.3.0
//   commit <40 hex digits>
//   source <SHA-256 of `git archive --format=tar <commit>`>
//   lock <SHA-256 of MODULE.bazel.lock>
//   toolchain clang 19.1.7 <SHA-256 of the clang that compiled it>
//   target x86_64-unknown-linux-gnu
//   file piac <SHA-256>
//   solver z3 5.4.1
//   abi 2
//   reproduced 2
//
// There is a `file` line for each file, in ascending byte order. An `ir`
// line joins when Pia IR has a version (ADR 0079).
struct ReleaseStatement {
  std::string version;
  std::string commit;
  std::string source;
  std::string lock;
  std::string toolchain; // name and version
  std::string toolchainHash;
  std::string target;
  std::map<std::string, std::string> files; // name to SHA-256
  std::string solver;
  unsigned abi = 0;
  // How many builders, each on infrastructure of its own, got these files.
  unsigned reproduced = 0;
};
inline constexpr std::string_view kReleaseKind = "pia-release";
std::string encode(const ReleaseStatement &s);
std::optional<ReleaseStatement> decodeRelease(std::string_view text,
                                              std::string &error);

// A release statement, the signature over it, and the certificate of the
// key that made it. Binary, with every length four big-endian bytes:
// "PIAREL" 0 1; the statement, a field; the certificate's text, a field;
// the signature, a field.
struct SignedRelease {
  std::string statement;
  KeyCertificate certificate;
  sign::Signature signature{};
};
std::string encode(const SignedRelease &r);
std::optional<SignedRelease> decodeSignedRelease(std::string_view bytes,
                                                 std::string &error);

// A release whose signatures hold.
struct Release {
  ReleaseStatement statement;
  std::string hash; // SHA-256 of the statement: a module's `release` line
  std::string root; // the root that vouches for it
  std::string key;  // the release key that signed it
};
// The release in `bytes`, if one of `roots` certified its key, for the
// series its version is in, and that key signed it. Nothing, with `error`
// set, otherwise.
std::optional<Release> checkRelease(std::string_view bytes,
                                    const std::vector<RootKey> &roots,
                                    std::string &error);

} // namespace pia::cert

#endif // PIA_CERT_RELEASE_H
