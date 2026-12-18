// Signed module statements and their envelopes (ADR 0111, step 2;
// docs/provenance.md).
//
// A module statement is Pia-owned canonical text that says what one build
// of a module produced and with what: the hashes of its certificate, of
// each interface it provides and of its object's code and data, the piac
// that built it, its sources, the statements of the modules it was proved
// against, and who built it. It holds no timestamps, paths or signatures,
// so a reproducible build gives the same bytes:
//
//   pia-module 1
//   module Image.Pixels
//   certificate <SHA-256 of the certificate section>
//   iface Image.Pixels.Ops <interface hash>
//   object x86_64-unknown-linux-gnu <objectHash>
//   compiler piac 0.2.0 <SHA-256 of the piac binary>
//   release -
//   source <SHA-256 of the source list>
//   import Pia.Mem.Pool <SHA-256 of that module's statement>
//   builder ci
//
// `release` names the signed release statement that names the compiler's
// measurement, `-` until releases are signed (ADR 0111, step 3). `ir`
// lines join when Pia IR does (ADR 0079).
//
// An envelope carries one statement and any number of signatures over it,
// each by a composite key (src/sign) in a role: `producer`, `builder`,
// `rebuilder` or `release`. The role is inside the signed bytes (the kind
// is `pia-module:<role>`), so a builder's signature cannot be relabelled
// a rebuilder's. Signers add signatures independently; adding one never
// changes the statement. An object holds its envelope in a section the
// object hash leaves out (`.pia_sig` on ELF, `__PIA_SIG,__sig` on Mach-O);
// an interface's is a detached `<name>.piai.piasig` file.
//
// The envelope is binary, big-endian lengths as in src/sign's signed bytes:
//
//   "PIAENV" 0x00 0x01
//   u32 length, statement
//   u32 count, then per signature:
//     u32 length, algorithm id; u32 length, role;
//     32 bytes, the key id; u32 length, the signature

#ifndef PIA_CERT_PROVENANCE_H
#define PIA_CERT_PROVENANCE_H

#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "cert/Certificate.h"
#include "sign/Sign.h"

namespace pia::cert {

// A module this one imports, and the SHA-256 of its statement.
struct Import {
  std::string module;
  std::string statement;
};

struct Statement {
  std::string module;
  std::string certificate; // SHA-256 of the certificate section, hex
  std::vector<Interface> ifaces;
  std::string target; // the object's target triple
  std::string object; // objectHash of the object
  std::string compilerVersion;
  std::string compiler; // SHA-256 of the piac binary
  std::string release = "-";
  std::string source; // sourceHash of the module's sources
  std::vector<Import> imports;
  std::string builder; // a CI workflow, a rebuilder's name, or `local`
};

std::string encode(const Statement &s);
std::optional<Statement> decodeStatement(std::string_view text,
                                         std::string &error);

// The roles a key signs a statement in (docs/provenance.md, "Keys").
bool isRole(std::string_view role);
// The kind a signature in `role` is over: `pia-module:<role>`.
std::string kindFor(std::string_view role);

struct EnvelopeSignature {
  std::string algorithm = std::string(sign::kAlgorithm);
  std::string role;
  std::string keyId; // hex, as sign::PublicKey::id()
  sign::Signature signature{};
};

struct Envelope {
  std::string statement;
  std::vector<EnvelopeSignature> signatures;
};

std::string encode(const Envelope &e);
std::optional<Envelope> decodeEnvelope(std::string_view bytes,
                                       std::string &error);

// The SHA-256 of what an object file means to a linker, leaving out its
// signature section, so signing an object never changes its hash: each
// other section's name, size, alignment and bytes, its relocations by
// symbol name, and the symbols. Tables a rewrite renumbers (ELF's symbol,
// string and relocation sections and address-significance table) are
// covered through what they describe, not their bytes. Nothing on error.
struct ObjectFacts {
  std::string hash;
  std::string certificate; // SHA-256 of the certificate section, if any
  std::optional<Envelope> envelope;
  std::string error;
};
ObjectFacts readObjectFacts(std::string_view bytes);

// The SHA-256 of a module's sources: of `<SHA-256 of the file> <name>`
// lines, sorted by name, so the same files under the same names give the
// same hash wherever they are checked out.
std::string sourceHash(
    const std::vector<std::pair<std::string, std::string>> &namesAndBytes);

// `object` with its signature section set to `envelope`'s bytes, added if
// it has none. Nothing, with `error` set, if the object cannot be
// rewritten.
std::optional<std::string> withEnvelope(std::string_view object,
                                        const Envelope &envelope,
                                        std::string &error);

// The statement `object` should have, from its own bytes and what the
// build knows. Nothing, with `error` set, when the object has no
// certificate or cannot be read.
struct BuildFacts {
  std::string compilerBytes; // the piac binary that built it
  std::vector<std::pair<std::string, std::string>> sources;
  // The statements of the modules it was proved against, as text.
  std::vector<std::string> imports;
  std::string builder;
};
std::optional<Statement> statementFor(std::string_view object,
                                      const BuildFacts &build,
                                      std::string &error);

// What is wrong with `statement` as a statement of `object`: its
// certificate or object hash differs, or nothing (empty).
std::string checkObject(const Statement &statement, std::string_view object);
// The same for an interface's text: an `iface` line must have its hash.
std::string checkInterface(const Statement &statement, std::string_view text);

// Adds a signature by `key` in `role` to `envelope`. False, with `error`
// set, for an unknown role, a key that already signed in that role, or a
// failure to sign.
bool addSignature(Envelope &envelope, const sign::SecretKey &key,
                  std::string_view role, std::string &error);

// Whether signature `s` of `envelope` verifies under `key`, whose id must
// be the one it names.
bool verifySignature(const Envelope &envelope, const EnvelopeSignature &s,
                     const sign::PublicKey &key);

} // namespace pia::cert

#endif // PIA_CERT_PROVENANCE_H
