// `pia-cert root` and `pia-cert release`: the Pia roots and signed releases
// (ADR 0111, step 3; src/cert/Release.h).
//
// Making a root and certifying a release key with it, which a person does
// with a hardware token (docs/release-signing.md). Nothing here holds a
// root's secret key: `root message` writes the bytes a token must sign, and
// `root certify` takes the signature it gave.
//
//   pia-cert root key --name=<name> -o <root.pub> <public-key.pem>
//   pia-cert root message --series=<x.y> -o <file> <release.pub>
//   pia-cert root certify --series=<x.y> --root=<root.pub>
//                         --signature=<file> -o <cert> <release.pub>
//   pia-cert root list               the roots this pia-cert trusts
//
// Signing a release, which the release workflow does:
//
//   pia-cert release statement --version= --commit= --source=<sha256>
//            --lock=<file> --toolchain=<name and version>
//            --compiler=<clang> --target=<triple> --solver=<name and version>
//            -o <file> <dir>         what is in <dir>, built once
//   pia-cert release reproduce -o <file> <statement> <statement>...
//                                    the statement that builders on
//                                    infrastructure of their own agree on,
//                                    with how many they are
//   pia-cert release sign --certificate=<cert> -o <piac.release> <statement>
//                                    signed with the key in PIA_RELEASE_KEY
//   pia-cert release check [--files=<dir>] <piac.release>
//                                    that the roots vouch for it, and that
//                                    <dir> has its files and no others
//   pia-cert release show <piac.release>
//                                    its statement, with nothing checked

#include "Release.h"
#include "Files.h"

#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <iostream>
#include <map>
#include <vector>

#include "cert/Certificate.h"
#include "security/roots/Roots.h"
#include "sign/Sign.h"
#include "support/Cat.h"

namespace pia::certtool {

namespace {

// How many builders must get the same files before a release is signed (ADR
// 0111, section 7).
constexpr unsigned kMinReproduced = 2;

int fail(const std::string &why, int status = 1) {
  std::cerr << "pia-cert: " << why << "\n";
  return status;
}

// A command's `--name=value` options, `-o <file>` among them as "-o", and
// its other arguments.
struct Options {
  std::map<std::string, std::string> named;
  std::vector<std::string> paths;
  bool ok = true;

  // Reads argv from `from`, taking only the options in `known`, each once.
  // All but those whose name ends in '?' must be given.
  Options(int argc, char **argv, int from, std::vector<std::string> known) {
    std::vector<std::string> optional;
    for (std::string &k : known)
      if (k.back() == '?') {
        k.pop_back();
        optional.push_back(k);
      }
    for (int i = from; i < argc; ++i) {
      std::string arg = argv[i];
      if (arg.empty() || arg[0] != '-') {
        paths.push_back(arg);
        continue;
      }
      std::string name = arg, value;
      if (std::size_t eq = arg.find('='); eq != std::string::npos) {
        name = arg.substr(0, eq);
        value = arg.substr(eq + 1);
      } else if (arg == "-o" && i + 1 < argc) {
        value = argv[++i];
      }
      ok &= !value.empty() &&
            std::find(known.begin(), known.end(), name) != known.end() &&
            named.emplace(name, value).second;
    }
    for (const std::string &k : known)
      ok &= named.contains(k) ||
            std::find(optional.begin(), optional.end(), k) != optional.end();
  }
  const std::string &operator[](const std::string &name) { return named[name]; }
};

std::optional<sign::PublicKey> readKey(const std::string &path) {
  std::optional<std::string> text = readAll(path);
  return text ? sign::readPublicKey(*text) : std::nullopt;
}

int rootKey(int argc, char **argv) {
  Options o(argc, argv, 3, {"--name", "-o"});
  if (!o.ok || o.paths.size() != 1)
    return releaseUsage();
  std::optional<std::string> pem = readAll(o.paths[0]);
  std::optional<sign::RootKeyBytes> bytes =
      pem ? cert::rootKeyFromPem(*pem) : std::nullopt;
  if (!bytes)
    return fail(cat(o.paths[0], " is not an Ed25519 public key in PEM"), 2);
  cert::RootKey key{*bytes, o["--name"]};
  std::string text = cert::encode(key);
  if (!cert::decodeRootKey(text))
    return fail("a root's name is one line of printable ASCII", 2);
  if (!writeNew(o["-o"], text, 0644))
    return fail(cat("cannot create ", o["-o"]), 2);
  std::cout << "root " << key.id() << "\n";
  return 0;
}

int rootMessage(int argc, char **argv) {
  Options o(argc, argv, 3, {"--series", "-o"});
  if (!o.ok || o.paths.size() != 1 || !cert::isSeries(o["--series"]))
    return releaseUsage();
  std::optional<sign::PublicKey> key = readKey(o.paths[0]);
  if (!key)
    return fail(cat(o.paths[0], " is not a release key's public file"), 2);
  std::string statement = cert::certificateStatement(o["--series"], *key);
  if (!replaceFile(o["-o"],
                   sign::rootSignedBytes(cert::kCertificateKind, statement)))
    return fail(cat("cannot write ", o["-o"]), 2);
  // What the person at the token is about to agree to.
  std::cout << statement;
  return 0;
}

int rootCertify(int argc, char **argv) {
  Options o(argc, argv, 3, {"--series", "--root", "--signature", "-o"});
  if (!o.ok || o.paths.size() != 1 || !cert::isSeries(o["--series"]))
    return releaseUsage();
  std::optional<sign::PublicKey> key = readKey(o.paths[0]);
  if (!key)
    return fail(cat(o.paths[0], " is not a release key's public file"), 2);
  std::optional<std::string> rootText = readAll(o["--root"]);
  std::optional<cert::RootKey> root =
      rootText ? cert::decodeRootKey(*rootText) : std::nullopt;
  if (!root)
    return fail(cat(o["--root"], " is not a root's key file"), 2);
  std::optional<std::string> signature = readAll(o["--signature"]);
  cert::KeyCertificate c;
  if (!signature || signature->size() != c.signature.size())
    return fail(cat(o["--signature"], " is not a raw 64-byte signature"), 2);
  c.series = o["--series"];
  c.key = *key;
  c.root = root->id();
  std::copy(signature->begin(), signature->end(), c.signature.begin());
  if (std::string why = cert::checkCertificate(c, {*root}); !why.empty())
    return fail(why);
  // Never overwritten: what a root signed stays in the log.
  if (!writeNew(o["-o"], cert::encode(c), 0644))
    return fail(cat("cannot create ", o["-o"]), 2);
  std::cout << "release key " << key->id() << " certified for " << c.series
            << " by root " << c.root << "\n";
  return 0;
}

int rootList() {
  for (const cert::RootKey &root : roots::trusted())
    std::cout << root.id() << " " << root.name << "\n";
  return 0;
}

// Files in a download that its release statement leaves out: the signed
// release itself, and the proved library, whose own list a builder key signs
// for this piac (ADR 0138, decision 7).
bool isListed(const std::string &name) {
  return name != cert::kReleaseFileName && !name.starts_with("lib/pia/");
}

// Each file under `dir` by its name there, with its SHA-256.
std::optional<std::map<std::string, std::string>>
measure(const std::filesystem::path &dir, std::string &error) {
  std::map<std::string, std::string> files;
  std::error_code ec;
  for (std::filesystem::recursive_directory_iterator it(dir, ec), end;
       !ec && it != end; it.increment(ec)) {
    std::string name = it->path().lexically_relative(dir).generic_string();
    if (it->is_symlink()) {
      error = cat(name, " is a symbolic link, which a release has none of");
      return std::nullopt;
    }
    if (it->is_directory() || !isListed(name))
      continue;
    std::optional<std::string> bytes = readAll(it->path().string());
    if (!bytes) {
      error = cat("cannot read ", it->path().string());
      return std::nullopt;
    }
    files.emplace(name, sign::sha256Hex(*bytes));
  }
  if (ec || files.empty()) {
    error = cat("there are no files in ", dir.string());
    return std::nullopt;
  }
  return files;
}

int releaseStatement(int argc, char **argv) {
  Options o(argc, argv, 3,
            {"--version", "--commit", "--source", "--lock", "--toolchain",
             "--compiler", "--target", "--solver", "-o"});
  if (!o.ok || o.paths.size() != 1)
    return releaseUsage();
  std::optional<std::string> lock = readAll(o["--lock"]);
  std::optional<std::string> clang = readAll(o["--compiler"]);
  if (!lock || !clang)
    return fail(cat("cannot read ", o[lock ? "--compiler" : "--lock"]), 2);
  std::string error;
  std::optional<std::map<std::string, std::string>> files =
      measure(o.paths[0], error);
  if (!files)
    return fail(error, 2);
  cert::ReleaseStatement s;
  s.version = o["--version"];
  s.commit = o["--commit"];
  s.source = o["--source"];
  s.lock = sign::sha256Hex(*lock);
  s.toolchain = o["--toolchain"];
  s.toolchainHash = sign::sha256Hex(*clang);
  s.target = o["--target"];
  s.files = std::move(*files);
  s.solver = o["--solver"];
  s.abi = cert::kAbiVersion;
  s.reproduced = 1;
  std::string text = cert::encode(s);
  if (!cert::decodeRelease(text, error))
    return fail(cat("these options do not make a release statement:\n", text),
                2);
  if (!replaceFile(o["-o"], text))
    return fail(cat("cannot write ", o["-o"]), 2);
  return 0;
}

std::optional<cert::ReleaseStatement> readStatement(const std::string &path) {
  std::optional<std::string> text = readAll(path);
  std::string error = "cannot be read";
  std::optional<cert::ReleaseStatement> s =
      text ? cert::decodeRelease(*text, error) : std::nullopt;
  if (!s)
    std::cerr << "pia-cert: " << path << ": " << error << "\n";
  return s;
}

void printDifferences(const cert::ReleaseStatement &a,
                      cert::ReleaseStatement b) {
  std::map<std::string, std::string> all = a.files;
  all.insert(b.files.begin(), b.files.end());
  for (const auto &entry : all) {
    const auto inA = a.files.find(entry.first);
    const auto inB = b.files.find(entry.first);
    if (inA == a.files.end() || inB == b.files.end() ||
        inA->second != inB->second)
      std::cerr << "  " << entry.first << " differs\n";
  }
  b.files = a.files;
  if (cert::encode(a) != cert::encode(b))
    std::cerr << "  they are of different builds: compare the two files\n";
}

int reproduce(int argc, char **argv) {
  Options o(argc, argv, 3, {"-o"});
  if (!o.ok || o.paths.size() < 2)
    return releaseUsage();
  std::optional<cert::ReleaseStatement> first = readStatement(o.paths[0]);
  if (!first)
    return 2;
  // A statement that already counts builders would count them twice.
  if (first->reproduced != 1)
    return fail(cat(o.paths[0], " is not of one build"), 2);
  bool same = true;
  for (std::size_t i = 1; i < o.paths.size(); ++i) {
    std::optional<cert::ReleaseStatement> other = readStatement(o.paths[i]);
    if (!other)
      return 2;
    if (cert::encode(*other) == cert::encode(*first))
      continue;
    same = false;
    std::cerr << "pia-cert: " << o.paths[i] << " is not what " << o.paths[0]
              << " says:\n";
    printDifferences(*first, *other);
  }
  if (!same)
    return 1;
  first->reproduced = static_cast<unsigned>(o.paths.size());
  if (!replaceFile(o["-o"], cert::encode(*first)))
    return fail(cat("cannot write ", o["-o"]), 2);
  std::cout << "reproduced " << first->reproduced << "\n";
  return 0;
}

int releaseSign(int argc, char **argv) {
  Options o(argc, argv, 3, {"--certificate", "-o"});
  if (!o.ok || o.paths.size() != 1)
    return releaseUsage();
  std::optional<cert::ReleaseStatement> s = readStatement(o.paths[0]);
  if (!s)
    return 2;
  if (s->reproduced < kMinReproduced)
    return fail(cat("only ", s->reproduced,
                    " builder made these files, and a "
                    "release is signed when ",
                    kMinReproduced,
                    " got the same ones (pia-cert release reproduce)"));
  std::string error = "cannot be read";
  std::optional<std::string> text = readAll(o["--certificate"]);
  std::optional<cert::KeyCertificate> c =
      text ? cert::decodeCertificate(*text, error) : std::nullopt;
  if (!c)
    return fail(cat(o["--certificate"], ": ", error), 2);
  const char *secret = std::getenv("PIA_RELEASE_KEY");
  std::optional<sign::SecretKey> key =
      secret ? sign::SecretKey::read(secret) : std::nullopt;
  if (!key || !(key->publicKey() == c->key))
    return fail(cat("PIA_RELEASE_KEY does not hold the secret key ",
                    c->key.id(), ", which the certificate is for"),
                2);
  cert::SignedRelease r;
  r.statement = cert::encode(*s);
  r.certificate = std::move(*c);
  std::optional<sign::Signature> signature =
      key->sign(cert::kReleaseKind, r.statement);
  if (!signature)
    return fail("signing failed", 2);
  r.signature = *signature;
  // Checked as a user's tool will check it, before anything is published:
  // the key must be certified, by a root compiled in here, for this series.
  std::string bytes = cert::encode(r);
  std::optional<cert::Release> good =
      cert::checkRelease(bytes, roots::trusted(), error);
  if (!good)
    return fail(cat("not signed: ", error));
  if (!replaceFile(o["-o"], bytes))
    return fail(cat("cannot write ", o["-o"]), 2);
  std::cout << "release " << good->hash << "\n";
  return 0;
}

int releaseCheck(int argc, char **argv) {
  Options o(argc, argv, 3, {"--files?"});
  if (!o.ok || o.paths.size() != 1)
    return releaseUsage();
  std::optional<std::string> bytes = readAll(o.paths[0]);
  if (!bytes)
    return fail(cat("cannot read ", o.paths[0]), 2);
  std::string error;
  std::optional<cert::Release> r =
      cert::checkRelease(*bytes, roots::trusted(), error);
  if (!r)
    return fail(cat(o.paths[0], ": ", error));
  if (o.named.contains("--files")) {
    std::optional<std::map<std::string, std::string>> files =
        measure(o["--files"], error);
    if (!files)
      return fail(error, 2);
    int wrong = 0;
    for (const auto &[name, hash] : r->statement.files)
      if (auto it = files->find(name); it == files->end())
        wrong = fail(cat(name, " is missing"));
      else if (it->second != hash)
        wrong = fail(cat(name, " is not the file the release names"));
    for (const auto &[name, hash] : *files)
      if (!r->statement.files.contains(name))
        wrong = fail(cat(name, " is not in the release"));
    if (wrong)
      return wrong;
  }
  std::cout << "pia " << r->statement.version << " for " << r->statement.target
            << ", commit " << r->statement.commit << "\nreproduced by "
            << r->statement.reproduced << " builders\nrelease key " << r->key
            << "\nroot " << r->root << "\n"
            << o.paths[0] << ": verified\n";
  return 0;
}

int releaseShow(int argc, char **argv) {
  Options o(argc, argv, 3, {});
  if (!o.ok || o.paths.size() != 1)
    return releaseUsage();
  std::optional<std::string> bytes = readAll(o.paths[0]);
  std::string error = "cannot be read";
  std::optional<cert::SignedRelease> r =
      bytes ? cert::decodeSignedRelease(*bytes, error) : std::nullopt;
  if (!r)
    return fail(cat(o.paths[0], ": ", error), 2);
  std::cout << r->statement << "release-key " << r->certificate.key.id()
            << "\nroot " << r->certificate.root << "\n";
  return 0;
}

} // namespace

int releaseUsage() {
  std::cerr
      << "       pia-cert root key --name=<name> -o <root.pub> <key.pem>\n"
         "       pia-cert root message --series=<x.y> -o <file> "
         "<release.pub>\n"
         "       pia-cert root certify --series=<x.y> --root=<root.pub>\n"
         "                             --signature=<file> -o <cert> "
         "<release.pub>\n"
         "       pia-cert root list\n"
         "       pia-cert release statement --version=<x.y.z> "
         "--commit=<sha>\n"
         "                --source=<sha256> --lock=<file> "
         "--toolchain=<name version>\n"
         "                --compiler=<clang> --target=<triple> "
         "--solver=<name version>\n"
         "                -o <file> <dir>\n"
         "       pia-cert release reproduce -o <file> <statement>...\n"
         "       pia-cert release sign --certificate=<cert> "
         "-o <piac.release> <statement>\n"
         "       pia-cert release check [--files=<dir>] <piac.release>\n"
         "       pia-cert release show <piac.release>\n";
  return 2;
}

int root(int argc, char **argv) {
  std::string command = argc > 2 ? argv[2] : "";
  if (command == "key")
    return rootKey(argc, argv);
  if (command == "message")
    return rootMessage(argc, argv);
  if (command == "certify")
    return rootCertify(argc, argv);
  if (command == "list" && argc == 3)
    return rootList();
  return releaseUsage();
}

int release(int argc, char **argv) {
  std::string command = argc > 2 ? argv[2] : "";
  if (command == "statement")
    return releaseStatement(argc, argv);
  if (command == "reproduce")
    return reproduce(argc, argv);
  if (command == "sign")
    return releaseSign(argc, argv);
  if (command == "check")
    return releaseCheck(argc, argv);
  if (command == "show")
    return releaseShow(argc, argv);
  return releaseUsage();
}

std::optional<cert::Release> releaseOf(const std::string &path,
                                       const std::string &compiler,
                                       std::string &error) {
  std::optional<std::string> bytes = readAll(path);
  if (!bytes) {
    error = "cannot be read";
    return std::nullopt;
  }
  std::optional<cert::Release> r =
      cert::checkRelease(*bytes, roots::trusted(), error);
  if (!r)
    return std::nullopt;
  auto piac = r->statement.files.find("piac");
  if (piac == r->statement.files.end() || piac->second != compiler) {
    error = cat("release ", r->statement.version, " for ", r->statement.target,
                " has no piac whose SHA-256 is ", compiler);
    return std::nullopt;
  }
  return r;
}

} // namespace pia::certtool
