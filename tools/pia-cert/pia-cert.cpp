// pia-cert: reads and checks the proof certificates in Pia objects
// (docs/abi.md, src/cert/Certificate.h, src/cert/Advisory.h).
//
//   pia-cert dump <object>         print the object's certificate
//   pia-cert check [options] <object>...
//                                  check that the objects link: every
//                                  interface one imports is provided by
//                                  another, with the hash it was proved
//                                  against, all for one Pia ABI version
//                                  and target, and none proved by a piac
//                                  or solver an advisory revokes.
//       --stamp=<file>             write the result to <file> too, for a
//                                  build to depend on
//       --advisories=<dir>         add the advisories in <dir>, newer than
//                                  the ones compiled in
//       --accept-advisory=<id>:<module>
//                                  let <module> through although <id>
//                                  revokes it; it becomes a trusted item
//       --require-released         refuse objects from an unstamped piac,
//                                  and ones whose proofs are signed by a
//                                  key that is not a project builder's
//       --require-proved-facts     refuse objects whose code was optimised
//                                  from facts resting on trusted items
//                                  (piac --optimise-from=trusted)
//       --require-proved           refuse objects with obligations accepted
//                                  unproved (piac --allow-unproved)
//   pia-cert advisories [--advisories=<dir>]
//                                  list the advisories this check applies
//   pia-cert keygen [--name=<name>] <secret-key> <public-key>
//                                  make a composite ML-DSA-65 + Ed25519
//                                  key pair (ADR 0111, section 10) and
//                                  write its two files; the secret one is
//                                  readable by its owner only, and neither
//                                  file may exist already
//   pia-cert statement --compiler=<piac> --builder=<name>
//                      [--source=<file>]... [--import=<file>]...
//                      [--release=<piac.release>] [-o <file>] <object>
//                                  print the module statement of a checked
//                                  object (ADR 0111, step 2; src/cert/
//                                  Provenance.h): its certificate, interface
//                                  and object hashes, the measurement of
//                                  the piac that built it, its sources by
//                                  the names given, and the statements of
//                                  the modules it imports, each read from a
//                                  statement file, a signed object or a
//                                  .piasig, one for every interface it was
//                                  proved against; --release names the
//                                  signed release the piac is from, and is
//                                  refused if it is not in it
//   pia-cert sign --key=<secret-key> --role=<role> [--statement=<file>]
//                 <object or interface>
//                                  add a signature in <role> (producer,
//                                  builder, rebuilder or release) to the
//                                  envelope in the object's .pia_sig /
//                                  __PIA_SIG,__sig section, or in the
//                                  interface's <file>.piasig, after checking
//                                  the statement names its bytes; the first
//                                  signature needs --statement
//   pia-cert verify --key=<public-key>... [--release=<piac.release>]
//                   <object or interface>
//                                  check that the statement names the bytes
//                                  and that each signature by a given key
//                                  verifies; passes when at least one does
//                                  and none fails; with --release, also that
//                                  the piac that built it is that signed
//                                  release's
//   pia-cert root ..., pia-cert release ...
//                                  the Pia roots, and signed releases
//                                  (Release.cpp)
//   pia-cert library --signer=<key id> --compiler=<piac> <folder>
//                                  list every file in a toolchain's library
//                                  folder by its SHA-256, and the piac it is
//                                  for, in the folder's library.signed,
//                                  sealed with the key in PIA_BUILDER_KEY
//                                  (ADR 0138, decision 7)
//   pia-cert library --show <file> print such a list, with the key id it
//                                  claims; it checks no signature
//   pia-cert facts <file>...       list the facts a `piac -g` build wrote
//                                  into the files' debug info (ADR 0098),
//                                  kept and dropped, each at its source
//                                  place with its first address; on macOS,
//                                  pass the binary and its .dSYM's DWARF
//
// Exit status: 0 when the check passes, 1 when it fails, 2 on bad usage
// or an object or advisory that cannot be read.

#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "Files.h"
#include "Release.h"
#include "cert/Advisory.h"
#include "cert/Certificate.h"
#include "cert/Facts.h"
#include "cert/LibraryList.h"
#include "cert/Provenance.h"
#include "cert/Release.h"
#include "security/builders/Builders.h"
#include "sign/Sign.h"
#include "support/Cat.h"
#include "syntax/Interfaces.h"

namespace {

using pia::cert::Advisory;
using pia::cert::Certificate;
using pia::certtool::readAll;
using pia::certtool::replaceFile;
using pia::certtool::writeNew;

int usage() {
  std::cerr << "usage: pia-cert dump <object>\n"
               "       pia-cert check [--stamp=<file>] [--advisories=<dir>]\n"
               "                      [--accept-advisory=<id>:<module>]\n"
               "                      [--require-released]\n"
               "                      [--require-proved-facts] "
               "[--require-proved] <object>...\n"
               "       pia-cert advisories [--advisories=<dir>]\n"
               "       pia-cert facts <file>...\n"
               "       pia-cert keygen [--name=<name>] <secret-key> "
               "<public-key>\n"
               "       pia-cert statement --compiler=<piac> --builder=<name> "
               "[--source=<file>]...\n"
               "                          [--import=<file>]... "
               "[--release=<piac.release>]\n"
               "                          [-o <file>] <object>\n"
               "       pia-cert sign --key=<secret-key> --role=<role> "
               "[--statement=<file>] <file>\n"
               "       pia-cert verify --key=<public-key>... "
               "[--release=<piac.release>] <file>\n"
               "       pia-cert library --signer=<key id> --compiler=<piac> "
               "<folder>\n"
               "       pia-cert library --show <file>\n";
  return pia::certtool::releaseUsage();
}

int keygen(int argc, char **argv) {
  std::string name;
  std::vector<std::string> paths;
  for (int i = 2; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg.rfind("--name=", 0) == 0)
      name = arg.substr(7);
    else if (arg.rfind("--", 0) == 0)
      return usage();
    else
      paths.push_back(arg);
  }
  if (paths.size() != 2 || name.find('\n') != std::string::npos)
    return usage();
  std::optional<pia::sign::SecretKey> key = pia::sign::SecretKey::generate();
  if (!key) {
    std::cerr << "pia-cert: no system random source\n";
    return 2;
  }
  if (!writeNew(paths[0], key->write(), 0600)) {
    std::cerr << "pia-cert: cannot create " << paths[0] << "\n";
    return 2;
  }
  if (!writeNew(paths[1], pia::sign::writePublicKey(key->publicKey(), name),
                0644)) {
    std::cerr << "pia-cert: cannot create " << paths[1] << "\n";
    return 2;
  }
  std::cout << "key " << key->publicKey().id() << "\n";
  return 0;
}

// Objects start with an ELF or Mach-O magic; anything else is an
// interface, whose envelope is detached.
bool isObject(std::string_view bytes) {
  return bytes.substr(0, 4) == "\x7f"
                               "ELF" ||
         bytes.substr(0, 4) == "\xcf\xfa\xed\xfe" ||
         bytes.substr(0, 4) == "\xce\xfa\xed\xfe";
}

// The envelope of the file at `path` (its section, or `<path>.piasig`), and
// the file's bytes. `error` is set when either cannot be read; `envelope`
// stays empty when the file is simply unsigned.
struct Signed {
  std::string bytes;
  bool object = false;
  std::optional<pia::cert::Envelope> envelope;
  std::string error;
};

Signed readSigned(const std::string &path) {
  Signed s;
  std::optional<std::string> bytes = readAll(path);
  if (!bytes) {
    s.error = "cannot read " + path;
    return s;
  }
  s.bytes = std::move(*bytes);
  s.object = isObject(s.bytes);
  if (s.object) {
    pia::cert::ObjectFacts facts = pia::cert::readObjectFacts(s.bytes);
    s.error = facts.error;
    s.envelope = std::move(facts.envelope);
    return s;
  }
  std::optional<std::string> detached = readAll(path + ".piasig");
  if (detached)
    s.envelope = pia::cert::decodeEnvelope(*detached, s.error);
  return s;
}

// The statement a file given to --import stands for: a statement's text,
// or the statement in a signed object's or a .piasig's envelope.
std::optional<std::string> importedStatement(const std::string &path,
                                             std::string &error) {
  std::optional<std::string> bytes = readAll(path);
  if (!bytes) {
    error = "cannot read " + path;
    return std::nullopt;
  }
  if (bytes->rfind("pia-module 1\n", 0) == 0)
    return bytes;
  std::optional<pia::cert::Envelope> e;
  if (isObject(*bytes)) {
    pia::cert::ObjectFacts facts = pia::cert::readObjectFacts(*bytes);
    error = facts.error;
    e = std::move(facts.envelope);
  } else {
    e = pia::cert::decodeEnvelope(*bytes, error);
  }
  if (!e) {
    if (error.empty())
      error = path + " holds no module statement";
    return std::nullopt;
  }
  return e->statement;
}

int statement(int argc, char **argv) {
  pia::cert::BuildFacts build;
  std::string compiler, output, releasePath;
  std::vector<std::string> paths;
  for (int i = 2; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg.rfind("--compiler=", 0) == 0) {
      compiler = arg.substr(11);
    } else if (arg.rfind("--builder=", 0) == 0) {
      build.builder = arg.substr(10);
    } else if (arg.rfind("--source=", 0) == 0) {
      std::optional<std::string> bytes = readAll(arg.substr(9));
      if (!bytes) {
        std::cerr << "pia-cert: cannot read " << arg.substr(9) << "\n";
        return 2;
      }
      build.sources.emplace_back(arg.substr(9), std::move(*bytes));
    } else if (arg.rfind("--import=", 0) == 0) {
      std::string error;
      std::optional<std::string> text = importedStatement(arg.substr(9), error);
      if (!text) {
        std::cerr << "pia-cert: " << error << "\n";
        return 2;
      }
      build.imports.push_back(std::move(*text));
    } else if (arg.rfind("--release=", 0) == 0) {
      releasePath = arg.substr(10);
    } else if (arg == "-o" && i + 1 < argc) {
      output = argv[++i];
    } else if (arg.rfind('-', 0) == 0) {
      return usage();
    } else {
      paths.push_back(arg);
    }
  }
  if (paths.size() != 1 || compiler.empty() || build.builder.empty() ||
      build.builder.find_first_of(" \n") != std::string::npos)
    return usage();
  std::optional<std::string> piac = readAll(compiler);
  std::optional<std::string> object = readAll(paths[0]);
  if (!piac || !object) {
    std::cerr << "pia-cert: cannot read " << (piac ? paths[0] : compiler)
              << "\n";
    return 2;
  }
  build.compilerBytes = std::move(*piac);
  std::string error;
  std::optional<pia::cert::Statement> s =
      pia::cert::statementFor(*object, build, error);
  if (!s) {
    std::cerr << "pia-cert: " << paths[0] << ": " << error << "\n";
    return 1;
  }
  if (!releasePath.empty()) {
    std::optional<pia::cert::Release> release =
        pia::certtool::releaseOf(releasePath, s->compiler, error);
    if (!release) {
      std::cerr << "pia-cert: " << releasePath << ": " << error << "\n";
      return 1;
    }
    s->release = release->hash;
  }
  std::string text = pia::cert::encode(*s);
  if (output.empty()) {
    std::cout << text;
    return 0;
  }
  if (!replaceFile(output, text)) {
    std::cerr << "pia-cert: cannot write " << output << "\n";
    return 2;
  }
  return 0;
}

// What is wrong with `statement` as the statement of the signed file `s`,
// or nothing.
std::string mismatch(const std::string &statement, const Signed &s) {
  std::string error;
  std::optional<pia::cert::Statement> parsed =
      pia::cert::decodeStatement(statement, error);
  if (!parsed)
    return error;
  return s.object
             ? pia::cert::checkObject(*parsed, s.bytes)
             : pia::cert::checkInterface(
                   *parsed,
                   pia::syntax::InterfaceArtifact{"", "", s.bytes}.identity());
}

int signFile(int argc, char **argv) {
  std::string keyPath, role, statementPath;
  std::vector<std::string> paths;
  for (int i = 2; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg.rfind("--key=", 0) == 0)
      keyPath = arg.substr(6);
    else if (arg.rfind("--role=", 0) == 0)
      role = arg.substr(7);
    else if (arg.rfind("--statement=", 0) == 0)
      statementPath = arg.substr(12);
    else if (arg.rfind('-', 0) == 0)
      return usage();
    else
      paths.push_back(arg);
  }
  if (paths.size() != 1 || keyPath.empty() || role.empty())
    return usage();
  const std::string &path = paths[0];
  std::optional<std::string> keyText = readAll(keyPath);
  std::optional<pia::sign::SecretKey> key =
      keyText ? pia::sign::SecretKey::read(*keyText) : std::nullopt;
  if (!key) {
    std::cerr << "pia-cert: " << keyPath << " is not a secret key\n";
    return 2;
  }
  Signed s = readSigned(path);
  if (!s.error.empty()) {
    std::cerr << "pia-cert: " << path << ": " << s.error << "\n";
    return 2;
  }
  pia::cert::Envelope envelope;
  if (s.envelope)
    envelope = *s.envelope;
  if (!statementPath.empty()) {
    std::optional<std::string> text = readAll(statementPath);
    if (!text) {
      std::cerr << "pia-cert: cannot read " << statementPath << "\n";
      return 2;
    }
    // Signers add to one statement; a different one is a different build.
    if (s.envelope && s.envelope->statement != *text) {
      std::cerr << "pia-cert: " << path
                << " is already signed over another statement\n";
      return 1;
    }
    envelope.statement = std::move(*text);
  } else if (!s.envelope) {
    std::cerr << "pia-cert: " << path
              << " has no statement yet: pass --statement=<file>\n";
    return 2;
  }
  if (std::string why = mismatch(envelope.statement, s); !why.empty()) {
    std::cerr << "pia-cert: " << path << ": " << why << "\n";
    return 1;
  }
  std::string error;
  if (!pia::cert::addSignature(envelope, *key, role, error)) {
    std::cerr << "pia-cert: " << error << "\n";
    return 1;
  }
  std::string out;
  if (s.object) {
    std::optional<std::string> rewritten =
        pia::cert::withEnvelope(s.bytes, envelope, error);
    if (!rewritten) {
      std::cerr << "pia-cert: " << path << ": " << error << "\n";
      return 2;
    }
    out = std::move(*rewritten);
  }
  std::string target = s.object ? path : path + ".piasig";
  if (!replaceFile(target, s.object ? out : pia::cert::encode(envelope))) {
    std::cerr << "pia-cert: cannot write " << target << "\n";
    return 2;
  }
  std::cout << "signed " << role << " " << key->publicKey().id() << "\n";
  return 0;
}

// `pia-cert library --show <file>`.
int showLibrary(const std::string &path) {
  std::optional<std::string> bytes = readAll(path);
  std::optional<pia::sign::Sealed> sealed =
      bytes ? pia::sign::readSeal(*bytes) : std::nullopt;
  std::optional<pia::cert::LibraryList> list =
      sealed ? pia::cert::readLibraryList(sealed->statement) : std::nullopt;
  if (!list) {
    std::cerr << "pia-cert: " << path << " is not a library's signed list\n";
    return 2;
  }
  std::cout << "signed-by " << sealed->keyId << "\ncompiler " << list->compiler
            << "\n";
  for (const auto &[name, hash] : list->files)
    std::cout << hash << "  " << name << "\n";
  return 0;
}

// `pia-cert library`: lists the files of a toolchain's library folder and
// seals the list. The folder is flat, so that piac can take it whole as an
// --iface-path.
int library(int argc, char **argv) {
  std::string signer, compiler;
  bool show = false;
  std::vector<std::string> paths;
  for (int i = 2; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg.rfind("--signer=", 0) == 0)
      signer = arg.substr(9);
    else if (arg.rfind("--compiler=", 0) == 0)
      compiler = arg.substr(11);
    else if (arg == "--show")
      show = true;
    else if (arg.rfind('-', 0) == 0)
      return usage();
    else
      paths.push_back(arg);
  }
  if (paths.size() != 1 || show != signer.empty() || show != compiler.empty())
    return usage();
  if (show)
    return showLibrary(paths[0]);
  const char *text = std::getenv("PIA_BUILDER_KEY");
  std::optional<pia::sign::SecretKey> key =
      text ? pia::sign::SecretKey::read(text) : std::nullopt;
  if (!key || key->publicKey().id() != signer) {
    std::cerr << "pia-cert: PIA_BUILDER_KEY does not hold the secret key "
              << signer << "\n";
    return 2;
  }
  std::optional<std::string> piac = readAll(compiler);
  if (!piac) {
    std::cerr << "pia-cert: cannot read " << compiler << "\n";
    return 2;
  }
  pia::cert::LibraryList list;
  list.compiler = pia::sign::sha256Hex(*piac);
  std::filesystem::path folder = paths[0];
  std::filesystem::path output = folder / pia::cert::kLibraryListName;
  std::error_code error;
  for (std::filesystem::directory_iterator it(folder, error), end;
       !error && it != end; it.increment(error)) {
    std::string name = it->path().filename().string();
    if (name == pia::cert::kLibraryListName)
      continue;
    std::optional<std::string> bytes =
        it->is_directory() ? std::nullopt : readAll(it->path().string());
    if (!bytes) {
      std::cerr << "pia-cert: " << it->path().string()
                << " is not a file that can be read\n";
      return 2;
    }
    list.files.emplace(name, pia::sign::sha256Hex(*bytes));
  }
  if (error || list.files.empty()) {
    std::cerr << "pia-cert: there are no files in " << paths[0] << "\n";
    return 2;
  }
  std::optional<std::string> statement = pia::cert::writeLibraryList(list);
  std::optional<std::string> sealed =
      statement ? pia::sign::seal(pia::cert::kLibraryKind, *statement, *key)
                : std::nullopt;
  std::ofstream out(output, std::ios::binary);
  if (!sealed || !(out << *sealed) || !out.flush()) {
    std::cerr << "pia-cert: cannot write " << output.string() << "\n";
    return 2;
  }
  std::cout << list.files.size() << " files\n";
  return 0;
}

int verifyFile(int argc, char **argv) {
  std::vector<std::pair<pia::sign::PublicKey, std::string>> keys;
  std::string releasePath;
  std::vector<std::string> paths;
  for (int i = 2; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg.rfind("--key=", 0) == 0) {
      std::optional<std::string> text = readAll(arg.substr(6));
      std::string name;
      std::optional<pia::sign::PublicKey> key =
          text ? pia::sign::readPublicKey(*text, &name) : std::nullopt;
      if (!key) {
        std::cerr << "pia-cert: " << arg.substr(6) << " is not a public key\n";
        return 2;
      }
      keys.emplace_back(*key, name);
    } else if (arg.rfind("--release=", 0) == 0) {
      releasePath = arg.substr(10);
    } else if (arg.rfind('-', 0) == 0) {
      return usage();
    } else {
      paths.push_back(arg);
    }
  }
  if (paths.size() != 1 || keys.empty())
    return usage();
  const std::string &path = paths[0];
  Signed s = readSigned(path);
  if (!s.error.empty()) {
    std::cerr << "pia-cert: " << path << ": " << s.error << "\n";
    return 2;
  }
  if (!s.envelope) {
    std::cout << path << ": not signed\n";
    return 1;
  }
  // The bytes first: a good signature over a statement of other bytes
  // vouches for nothing here.
  if (std::string why = mismatch(s.envelope->statement, s); !why.empty()) {
    std::cout << path << ": " << why << "\n";
    return 1;
  }
  unsigned good = 0, bad = 0;
  for (const pia::cert::EnvelopeSignature &sig : s.envelope->signatures) {
    auto key = std::find_if(keys.begin(), keys.end(), [&](const auto &k) {
      return k.first.id() == sig.keyId;
    });
    std::cout << sig.role << " " << sig.keyId;
    if (key == keys.end()) {
      std::cout << ": not checked, key not given\n";
      continue;
    }
    if (!key->second.empty())
      std::cout << " (" << key->second << ")";
    bool ok = pia::cert::verifySignature(*s.envelope, sig, key->first);
    ++(ok ? good : bad);
    std::cout << (ok ? ": good\n" : ": BAD\n");
  }
  if (bad != 0 || good == 0) {
    std::cout << path << ": "
              << (bad ? "a signature does not verify"
                      : "no signature by a given key")
              << "\n";
    return 1;
  }
  if (!releasePath.empty()) {
    std::string error;
    std::optional<pia::cert::Statement> parsed =
        pia::cert::decodeStatement(s.envelope->statement, error);
    std::optional<pia::cert::Release> release =
        parsed ? pia::certtool::releaseOf(releasePath, parsed->compiler, error)
               : std::nullopt;
    if (release && release->hash != parsed->release) {
      error = "the statement names another release";
      release.reset();
    }
    if (!release) {
      std::cout << path << ": " << releasePath << ": " << error << "\n";
      return 1;
    }
    std::cout << "built by piac " << release->statement.version
              << ", release key " << release->key << ", root " << release->root
              << "\n";
  }
  std::cout << path << ": verified\n";
  return 0;
}

void dumpEnvelope(const pia::cert::Envelope &e) {
  std::cout << "statement\n";
  std::string_view rest = e.statement;
  while (!rest.empty()) {
    std::size_t nl = rest.find('\n');
    std::cout << "  " << rest.substr(0, nl) << "\n";
    rest.remove_prefix(nl == std::string_view::npos ? rest.size() : nl + 1);
  }
  for (const pia::cert::EnvelopeSignature &s : e.signatures)
    std::cout << "signature " << s.role << " " << s.algorithm << " " << s.keyId
              << "\n";
}

// Whether `id` names a key in security/builders, compiled in here as in piac.
bool isBuilder(const std::string &id) {
  for (const pia::sign::PublicKey &key : pia::builders::trusted())
    if (key.id() == id)
      return true;
  return false;
}

void dump(const Certificate &c) {
  std::cout << "module " << (c.module.empty() ? "(program)" : c.module) << "\n";
  // Formats 1 and 2 record no ABI version or prover (ADR 0073).
  if (c.abi != 0)
    std::cout << "abi " << c.abi << " " << c.target << "\n";
  if (!c.prover.empty())
    std::cout << "prover piac " << c.prover << "\n";
  for (const pia::cert::Solver &v : c.solvers)
    std::cout << "solver " << v.name << " " << v.version << "\n";
  if (c.engines) {
    std::cout << "engines";
    for (size_t i = 0; i < c.engines->size(); ++i)
      std::cout << (i ? "," : " ") << (*c.engines)[i];
    std::cout << (c.engines->empty() ? " -\n" : "\n");
  }
  if (c.allowedUnproved())
    std::cout << "flags allowed_unproved\n";
  for (const pia::cert::Interface &i : c.provides)
    std::cout << "provides " << i.name << " " << i.hash << "\n";
  for (const pia::cert::Interface &i : c.requires_)
    std::cout << "requires " << i.name << " " << i.hash << "\n";
  for (const pia::cert::Trusted &t : c.trusted) {
    std::cout << "trusted " << t.kind << " " << t.name << " " << t.hash;
    for (size_t i = 0; i < t.detail.size(); ++i)
      std::cout << (i ? ", " : " (") << t.detail[i];
    std::cout << (t.detail.empty() ? "\n" : ")\n");
  }
  for (const pia::cert::LeanFact &f : c.lean) {
    std::cout << "proved lean " << f.name << " " << f.statement << " by "
              << f.theorem << " (" << f.toolchain << "; axioms";
    for (const std::string &a : f.axioms)
      std::cout << " " << a;
    std::cout << (f.axioms.empty() ? " none)\n" : ")\n");
    for (const auto &[member, term] : f.pins)
      std::cout << "pinned " << f.name << " " << member << " = " << term
                << "\n";
  }
  for (const pia::cert::Refines &r : c.refines)
    std::cout << "refines " << r.type << " " << r.sort << " " << r.operation
              << (r.function.empty() ? "" : " by ") << r.function << " ("
              << r.by << ")\n";
  if (c.tested) {
    for (const pia::cert::Tested::Walk &w : c.tested->walks)
      std::cout << "tested " << w.function << " as " << w.operation << " in "
                << w.runs << " walks, seed " << w.seed << "\n";
    for (const auto &[axiom, n] : c.tested->laws)
      std::cout << "tested " << axiom << " at " << n << " instances\n";
    std::cout << "tested by piac " << c.tested->prover << " on "
              << c.tested->target << "\n";
    for (const pia::cert::Interface &f : c.tested->linked)
      std::cout << "tested with " << f.name << " " << f.hash << "\n";
  }
  for (const pia::cert::Derived &d : c.derived)
    std::cout << "derived " << d.function << (d.kept ? " may keep " : " lends ")
              << d.name << "\n";
  for (const pia::cert::Derived &d : c.relies)
    std::cout << "relies on " << d.function << " not keeping " << d.name
              << "\n";
  if (c.init) {
    std::cout << "init after";
    for (size_t i = 0; i < c.init->after.size(); ++i)
      std::cout << (i ? ", " : " ") << c.init->after[i];
    if (c.init->after.empty())
      std::cout << " nothing";
    if (!c.init->error.empty())
      std::cout << ", may fail with " << c.init->error;
    std::cout << "\n";
  }
  if (!c.manifest.empty())
    std::cout << pia::cert::manifestLine(c.manifest, c.manifestChecked);
  if (!c.signer.empty())
    std::cout << "signer " << c.signer
              << (isBuilder(c.signer) ? " (a project builder)\n"
                                      : " (not a project builder)\n");
  // Formats 1 to 3 do not say what the optimiser believed (ADR 0098).
  if (!c.optimiseFrom.empty())
    std::cout << "optimise-from " << c.optimiseFrom << "\n";
  for (const pia::cert::TrustedFact &f : c.trustedFacts) {
    std::cout << "trusted fact " << f.kind << " at " << f.line << ":"
              << f.column;
    if (!f.subject.empty())
      std::cout << " of '" << f.subject << "'";
    std::cout << " in '" << f.function << "'";
    for (size_t i = 0; i < f.goals.size(); ++i)
      std::cout << (i                     ? ", "
                    : f.goals.size() == 1 ? " (goal "
                                          : " (goals ")
                << f.goals[i];
    std::cout << (f.goals.empty() ? "" : ")") << " rests on ";
    for (size_t i = 0; i < f.items.size(); ++i)
      std::cout << (i ? "; " : "") << f.items[i];
    std::cout << (f.items.empty() ? "nothing named\n" : "\n");
  }
  for (const pia::cert::Unproved &u : c.unproved)
    std::cout << "trusted unproved at " << u.line << ":" << u.column << " in '"
              << u.function << "': " << u.claim << "\n";
  for (const pia::cert::StackUse &s : c.stacks) {
    std::cout << "stack " << s.bytes << " bytes";
    if (s.limit)
      std::cout << " of the " << *s.limit << " stated by";
    else
      std::cout << " in each frame of";
    std::cout << " '" << s.function << "'\n";
  }
}

std::string range(const pia::cert::Range &r) {
  return pia::cat(r.introduced, " to ", (r.fixed.empty() ? "now" : r.fixed));
}

void list(const std::vector<Advisory> &advisories) {
  for (const Advisory &a : advisories) {
    std::cout << a.id << " " << a.severity << "\n";
    std::cout << "  " << a.summary << "\n";
    if (a.piac)
      std::cout << "  piac " << range(*a.piac) << "\n";
    for (const auto &[name, r] : a.solvers)
      std::cout << "  " << name << " " << range(r) << "\n";
    if (!a.engines.empty()) {
      std::cout << "  engines";
      for (size_t i = 0; i < a.engines.size(); ++i)
        std::cout << (i ? "," : " ") << a.engines[i];
      std::cout << "\n";
    }
    if (!a.fixedBy.empty())
      std::cout << "  fixed by " << a.fixedBy << "\n";
  }
}

// The name an object is accepted by: its module, or its path for a
// program without a module header.
std::string nameOf(const std::string &path, const Certificate &c) {
  return c.module.empty() ? path : c.module;
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 2)
    return usage();
  std::string command = argv[1];
  if (command == "keygen")
    return keygen(argc, argv);
  if (command == "statement")
    return statement(argc, argv);
  if (command == "sign")
    return signFile(argc, argv);
  if (command == "verify")
    return verifyFile(argc, argv);
  if (command == "library")
    return library(argc, argv);
  if (command == "root")
    return pia::certtool::root(argc, argv);
  if (command == "release")
    return pia::certtool::release(argc, argv);
  if (command != "dump" && command != "check" && command != "advisories" &&
      command != "facts")
    return usage();
  std::string stamp;
  bool requireReleased = false;
  bool requireProvedFacts = false;
  bool requireProved = false;
  std::vector<std::string> paths;
  std::vector<Advisory> advisories = pia::cert::builtinAdvisories();
  // Each accepted (advisory, module) pair, and whether it was used.
  std::vector<std::pair<std::pair<std::string, std::string>, bool>> accepted;
  for (int i = 2; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg.rfind("--", 0) != 0) {
      paths.push_back(arg);
      continue;
    }
    if (arg.rfind("--advisories=", 0) == 0 && command != "dump" &&
        command != "facts") {
      std::string error;
      if (!pia::cert::readAdvisories(arg.substr(13), advisories, error)) {
        std::cerr << "pia-cert: " << error << "\n";
        return 2;
      }
    } else if (arg.rfind("--stamp=", 0) == 0 && command == "check") {
      stamp = arg.substr(8);
      if (stamp.empty())
        return usage();
    } else if (arg.rfind("--accept-advisory=", 0) == 0 && command == "check") {
      std::string what = arg.substr(18);
      size_t colon = what.find(':');
      if (colon == std::string::npos || colon == 0 ||
          colon + 1 == what.size()) {
        std::cerr << "pia-cert: --accept-advisory takes <id>:<module>\n";
        return 2;
      }
      accepted.push_back(
          {{what.substr(0, colon), what.substr(colon + 1)}, false});
    } else if (arg == "--require-released" && command == "check") {
      requireReleased = true;
    } else if (arg == "--require-proved-facts" && command == "check") {
      requireProvedFacts = true;
    } else if (arg == "--require-proved" && command == "check") {
      requireProved = true;
    } else {
      return usage();
    }
  }
  if (command == "advisories") {
    if (!paths.empty())
      return usage();
    list(advisories);
    return 0;
  }
  if (paths.empty() || (command == "dump" && paths.size() != 1))
    return usage();
  if (command == "facts") {
    std::vector<pia::cert::DebugFact> facts;
    for (const std::string &path : paths) {
      std::string error;
      if (!pia::cert::readFacts(path, facts, error)) {
        std::cerr << "pia-cert: " << path << ": " << error << "\n";
        return 2;
      }
    }
    for (const pia::cert::DebugFact &f : facts)
      std::cout << pia::cert::format(f) << "\n";
    return 0;
  }
  // An acceptance must name a known advisory, so a typo does not let a
  // module through silently later, when an advisory with that id appears.
  for (const auto &entry : accepted) {
    const std::string &id = entry.first.first;
    if (std::none_of(advisories.begin(), advisories.end(),
                     [&](const Advisory &a) { return a.id == id; })) {
      std::cerr << "pia-cert: --accept-advisory names " << id
                << ", which is not a known advisory\n";
      return 2;
    }
  }

  std::vector<std::pair<std::string, Certificate>> objects;
  for (const std::string &path : paths) {
    pia::cert::Read r = pia::cert::readObject(path);
    if (!r.error.empty()) {
      std::cerr << "pia-cert: " << path << ": " << r.error << "\n";
      return 2;
    }
    // An object without a certificate is not Pia's (a C harness, say), and
    // the check has nothing to say about it.
    if (!r.cert) {
      if (command == "dump") {
        std::cerr << "pia-cert: " << path << " has no Pia certificate\n";
        return 2;
      }
      continue;
    }
    objects.emplace_back(path, std::move(*r.cert));
  }
  if (command == "dump") {
    dump(objects.front().second);
    Signed signedFile = readSigned(paths.front());
    if (!signedFile.error.empty()) {
      std::cerr << "pia-cert: " << paths.front() << ": " << signedFile.error
                << "\n";
      return 2;
    }
    if (signedFile.envelope)
      dumpEnvelope(*signedFile.envelope);
    return 0;
  }

  std::vector<std::string> problems = pia::cert::checkLink(objects);
  std::vector<std::string> trusted;
  for (const auto &[path, cert] : objects) {
    std::string name = nameOf(path, cert);
    if (requireReleased && (cert.prover.empty() || cert.prover == "dev"))
      problems.push_back(
          pia::cat("'", path, "' was built by an unstamped piac (",
                   (cert.prover.empty() ? "unknown" : cert.prover),
                   "), and --require-released refuses those"));
    // Proofs a machine's own key signed are only as good as that machine
    // (ADR 0138, section 5): fine to link, never a release.
    if (!cert.signer.empty() && !isBuilder(cert.signer)) {
      if (requireReleased)
        problems.push_back(pia::cat(
            "'", path, "' has proofs signed by key ", cert.signer,
            ", not a project builder's, and --require-released refuses those"));
      else
        trusted.push_back(pia::cat("trusted key ", cert.signer, " ", name));
    }
    // Code optimised from a trusted fact is only as sound as the trusted
    // items under it, so the check says so, and can refuse it (ADR 0098,
    // section 5).
    if (!cert.trustedFacts.empty()) {
      size_t n = cert.trustedFacts.size();
      if (requireProvedFacts)
        problems.push_back(
            pia::cat("'", path, "' was optimised from ", n,
                     (n == 1 ? " fact that rests" : " facts that rest"),
                     " on a trusted item (--optimise-from=trusted), and "
                     "--require-proved-facts refuses those"));
      else
        trusted.push_back(pia::cat("trusted facts ", name, " (", n,
                                   ", by --optimise-from=trusted)"));
    }
    // An obligation accepted unproved is a trusted item, which a policy of
    // proofs only refuses (docs/abi.md, "Trusted items"; #1150).
    if (cert.allowedUnproved()) {
      size_t n = cert.unproved.size();
      std::string count = pia::cat(n, (n == 1 ? " obligation" : " obligations"),
                                   " accepted by --allow-unproved");
      std::string line;
      if (requireProved) {
        line = pia::cat("'", path, "' has ");
        line += count;
        line += ", and --require-proved refuses those";
        problems.push_back(std::move(line));
      } else {
        line = pia::cat("trusted unproved ", name, " (");
        line += count;
        line += ")";
        trusted.push_back(std::move(line));
      }
    }
    for (const Advisory &a : advisories) {
      std::optional<std::string> why = pia::cert::matches(cert, a);
      if (!why)
        continue;
      auto accept = std::find_if(
          accepted.begin(), accepted.end(), [&](const auto &entry) {
            return entry.first.first == a.id && entry.first.second == name;
          });
      if (accept != accepted.end()) {
        accept->second = true;
        trusted.push_back(pia::cat("trusted advisory ", a.id, " ", name));
        continue;
      }
      std::string fix =
          a.piac && !a.piac->fixed.empty()
              ? pia::cat("rebuild it with piac ", a.piac->fixed, " or later")
              : "rebuild it with a piac that fixes it";
      if (!a.fixedBy.empty())
        fix += pia::cat(" (", a.fixedBy, ")");
      problems.push_back(pia::cat(
          "'", path, "': ", (cert.module.empty() ? "the program" : cert.module),
          " ", *why, ", which ", a.id, " revokes (", a.summary, "): ", fix,
          ", or accept it with --accept-advisory=", a.id, ":", name));
    }
  }
  for (const auto &[pair, used] : accepted)
    if (!used)
      std::cerr << "pia-cert: warning: --accept-advisory=" << pair.first << ":"
                << pair.second << " matches no object, so it can be removed\n";
  for (const std::string &p : problems)
    std::cerr << "pia-cert: " << p << "\n";
  if (!problems.empty())
    return 1;
  std::string result;
  for (const std::string &t : trusted)
    result += pia::cat("pia-cert: ", t, "\n");
  result +=
      pia::cat("pia-cert: ", objects.size(),
               (objects.size() == 1 ? " object links\n" : " objects link\n"));
  std::cout << result;
  if (!stamp.empty()) {
    std::ofstream out(stamp);
    out << result;
    if (!out) {
      std::cerr << "pia-cert: cannot write " << stamp << "\n";
      return 2;
    }
  }
  return 0;
}
