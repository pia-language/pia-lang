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
//       --require-released         refuse objects from an unstamped piac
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
//   pia-cert facts <file>...       list the facts a `piac -g` build wrote
//                                  into the files' debug info (ADR 0098),
//                                  kept and dropped, each at its source
//                                  place with its first address; on macOS,
//                                  pass the binary and its .dSYM's DWARF
//
// Exit status: 0 when the check passes, 1 when it fails, 2 on bad usage
// or an object or advisory that cannot be read.

#include <algorithm>
#include <fcntl.h>
#include <fstream>
#include <iostream>
#include <optional>
#include <set>
#include <string>
#include <unistd.h>
#include <utility>
#include <vector>

#include "cert/Advisory.h"
#include "cert/Certificate.h"
#include "cert/Facts.h"
#include "sign/Sign.h"
#include "support/Cat.h"

namespace {

using pia::cert::Advisory;
using pia::cert::Certificate;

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
               "<public-key>\n";
  return 2;
}

// Writes `text` to a new file `path` with permission bits `mode`; false if
// the file exists or cannot be written, so a key is never overwritten.
bool writeNew(const std::string &path, const std::string &text, int mode) {
  int fd = open(path.c_str(), O_WRONLY | O_CREAT | O_EXCL, mode);
  if (fd < 0)
    return false;
  bool ok =
      write(fd, text.data(), text.size()) == static_cast<ssize_t>(text.size());
  return close(fd) == 0 && ok;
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
  }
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
