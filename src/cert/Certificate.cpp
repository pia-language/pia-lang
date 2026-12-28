#include "cert/Certificate.h"

#include <algorithm>
#include <array>
#include <map>
#include <sstream>

#include "support/Cat.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/Twine.h"
#include "llvm/Object/ObjectFile.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/SHA256.h"

namespace pia::cert {

namespace {

constexpr char kMagic[] = "PIAC";
constexpr size_t kHeader = 12; // magic, format, body length

void putU32(std::string &out, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    out += char((v >> (8 * i)) & 0xff);
}

uint32_t getU32(std::string_view in, size_t at) {
  uint32_t v = 0;
  for (int i = 0; i < 4; ++i)
    v |= uint32_t(uint8_t(in[at + i])) << (8 * i);
  return v;
}

// The section's name as an object file lists it, without the segment.
bool isCertSection(llvm::StringRef name) {
  return name == "__pia_cert" || name == ".pia_cert";
}

// The rest of a `trusted <kind> <name> <hash> <detail>` line, whose first
// two words are already read as `kind` and `name`.
bool readTrusted(std::istringstream &words, const std::string &kind,
                 const std::string &name, Certificate &c) {
  std::string hash, detail;
  words >> hash >> detail;
  if (kind.empty() || name.empty() || hash.size() != 64 || detail.empty())
    return false;
  Trusted t{kind, name, hash, {}};
  if (detail != "-")
    for (llvm::StringRef d : llvm::split(detail, ','))
      t.detail.push_back(d.str());
  c.trusted.push_back(std::move(t));
  return true;
}

// The rest of an `abi <version> <triple>` line. Version 0 means "none", so
// it is not a version a certificate can state.
bool readAbi(const std::string &version, const std::string &triple,
             Certificate &c) {
  if (version.empty() || triple.empty() ||
      version.find_first_not_of("0123456789") != std::string::npos ||
      version.size() > 9)
    return false;
  c.abi = unsigned(std::stoul(version));
  c.target = triple;
  return c.abi != 0;
}

// The rest of a `proved lean <name> <hash> <theorem> <toolchain> <axioms>`
// line, whose first three words are already read.
bool readLean(std::istringstream &words, const std::string &name,
              Certificate &c) {
  std::string hash, theorem, toolchain, axioms;
  words >> hash >> theorem >> toolchain >> axioms;
  if (name.empty() || hash.size() != 64 || theorem.empty() ||
      toolchain.empty() || axioms.empty())
    return false;
  LeanFact f{name, hash, theorem, toolchain, {}, {}};
  if (axioms != "-")
    for (llvm::StringRef a : llvm::split(axioms, ','))
      f.axioms.push_back(a.str());
  c.lean.push_back(std::move(f));
  return true;
}

// The rest of a `refines <type> <sort> <operation> <function> <by>` line,
// whose first three words are already read.
bool readRefines(std::istringstream &words, const std::string &type,
                 const std::string &sort, Certificate &c) {
  Refines r{type, sort, "", "", ""};
  words >> r.operation >> r.function >> r.by;
  const bool none = r.function == "-";
  if (sort.empty() || r.function.empty() || none != (r.by == "spec-only") ||
      (!none && r.by != "goal" && r.by != "trusted"))
    return false;
  if (none)
    r.function.clear();
  c.refines.push_back(std::move(r));
  return true;
}

// The rest of a `tested <what> <name> ...` line, whose first three words are
// already read.
bool readTested(std::istringstream &words, const std::string &what,
                const std::string &name, Certificate &c) {
  if (!c.tested)
    c.tested.emplace();
  Tested &t = *c.tested;
  std::string extra;
  if (what == "walk") {
    Tested::Walk w;
    w.operation = name;
    words >> w.function >> w.runs >> w.seed;
    t.walks.push_back(w);
    return words && w.runs > 0 && !(words >> extra);
  }
  if (what == "law") {
    unsigned long long n = 0;
    words >> n;
    t.laws.emplace_back(name, n);
    return words && n > 0 && !(words >> extra);
  }
  if (what == "by") {
    t.prover = name;
    words >> t.target;
    return !t.target.empty() && !(words >> extra);
  }
  // A file's name may hold spaces, so it is the rest of the line.
  std::string file;
  std::getline(words >> std::ws, file);
  t.linked.push_back({file, name});
  return what == "with" && name.size() == 64 && !file.empty();
}

// The parts of `list`, separated by `; `, or none for `-`.
std::vector<std::string> splitList(llvm::StringRef list) {
  std::vector<std::string> out;
  if (list == "-")
    return out;
  llvm::SmallVector<llvm::StringRef> parts;
  list.split(parts, "; ");
  for (llvm::StringRef p : parts)
    out.push_back(p.str());
  return out;
}

// `items` separated by `; `, or `-` for none.
std::string joinList(const std::vector<std::string> &items) {
  std::string out;
  for (const std::string &i : items)
    out += (out.empty() ? "" : "; ") + i;
  return out.empty() ? "-" : out;
}

// The rest of a `trusted fact <kind> <line>:<col> <subject> in <function>
// by <goals> rests on <items>` line, whose first two words are already
// read and whose third, the kind, is `kind`. A generic instance's name has
// spaces, as in `sum<i32, 8>`, so the function runs up to the last ` by `
// before ` rests on `.
bool readTrustedFact(std::istringstream &words, const std::string &kind,
                     Certificate &c) {
  std::string at, subject, in, rest;
  words >> at >> subject >> in;
  std::getline(words >> std::ws, rest);
  auto [head, items] = llvm::StringRef(rest).split(" rests on ");
  auto [function, goals] = head.rsplit(" by ");
  auto [line, column] = llvm::StringRef(at).split(':');
  TrustedFact f{kind,
                function.str(),
                0,
                0,
                subject == "-" ? "" : subject,
                splitList(goals),
                splitList(items)};
  if (kind.empty() || subject.empty() || in != "in" || function.empty() ||
      goals.empty() || items.empty() || line.getAsInteger(10, f.line) ||
      column.getAsInteger(10, f.column))
    return false;
  c.trustedFacts.push_back(std::move(f));
  return true;
}

// The rest of a `trusted unproved <line>:<col> in <function>: <claim>`
// line, whose first two words are already read and whose third, the place,
// is `at`. A claim may hold `: `, a function's name does not.
bool readUnproved(std::istringstream &words, const std::string &at,
                  Certificate &c) {
  std::string in, rest;
  words >> in;
  std::getline(words >> std::ws, rest);
  auto [function, claim] = llvm::StringRef(rest).split(": ");
  auto [line, column] = llvm::StringRef(at).split(':');
  Unproved u{0, 0, function.str(), claim.str()};
  if (in != "in" || function.empty() || claim.empty() ||
      line.getAsInteger(10, u.line) || column.getAsInteger(10, u.column))
    return false;
  c.unproved.push_back(std::move(u));
  return true;
}

std::string joined(const std::vector<std::string> &items) {
  std::string out;
  for (const std::string &i : items)
    out += (out.empty() ? "" : ",") + i;
  return out.empty() ? "-" : out;
}

} // namespace

std::string sectionFor(std::string_view triple) {
  bool macho = triple.find("apple") != std::string_view::npos ||
               triple.find("darwin") != std::string_view::npos ||
               triple.find("macos") != std::string_view::npos;
  return macho ? "__TEXT,__pia_cert" : ".pia_cert";
}

std::string interfaceHash(std::string_view text) {
  std::array<uint8_t, 32> digest = llvm::SHA256::hash(llvm::ArrayRef<uint8_t>(
      reinterpret_cast<const uint8_t *>(text.data()), text.size()));
  return llvm::toHex(digest, /*LowerCase=*/true);
}

std::string manifestLine(std::string_view manifest, bool checked) {
  // A Twine joins the pieces lazily and fills one buffer in str().
  return (llvm::Twine("manifest ") + (checked ? "checked " : "pending ") +
          llvm::StringRef(manifest) + "\n")
      .str();
}

std::string encode(const Certificate &c) {
  std::string body = "module";
  if (!c.module.empty())
    body += cat(" ", c.module);
  body += "\n";
  if (c.abi != 0)
    body += cat("abi ", c.abi, " ", c.target, "\n");
  if (!c.prover.empty())
    body += cat("prover piac ", c.prover, "\n");
  for (const Solver &s : c.solvers)
    body += cat("solver ", s.name, " ", s.version, "\n");
  if (c.engines) {
    std::string list;
    // An engine name is one word without commas, or the line would not
    // read back, so a name that is not one is left out.
    for (const std::string &e : *c.engines)
      if (!e.empty() && e.find_first_of(", \t\n") == std::string::npos)
        list += (list.empty() ? "" : ",") + e;
    body += cat("engines ", (list.empty() ? "-" : list), "\n");
  }
  if (c.allowedUnproved())
    body += "flags allowed_unproved\n";
  for (const Interface &i : c.provides)
    body += cat("provides ", i.name, " ", i.hash, "\n");
  for (const Interface &i : c.requires_)
    body += cat("requires ", i.name, " ", i.hash, "\n");
  for (const Trusted &t : c.trusted)
    body += cat("trusted ", t.kind, " ", t.name, " ", t.hash, " ",
                joined(t.detail), "\n");
  for (const LeanFact &f : c.lean) {
    body += cat("proved lean ", f.name, " ", f.statement, " ", f.theorem, " ",
                f.toolchain, " ", joined(f.axioms), "\n");
    for (const auto &[member, term] : f.pins)
      body += cat("pinned ", f.name, " ", member, " ", term, "\n");
  }
  for (const Refines &r : c.refines)
    body += cat("refines ", r.type, " ", r.sort, " ", r.operation, " ",
                r.function.empty() ? "-" : r.function, " ", r.by, "\n");
  if (c.tested) {
    for (const Tested::Walk &w : c.tested->walks)
      body += cat("tested walk ", w.operation, " ", w.function, " ", w.runs,
                  " ", w.seed, "\n");
    for (const auto &[axiom, n] : c.tested->laws)
      body += cat("tested law ", axiom, " ", n, "\n");
    body += cat("tested by ", c.tested->prover, " ", c.tested->target, "\n");
    for (const Interface &f : c.tested->linked)
      body += cat("tested with ", f.hash, " ", f.name, "\n");
  }
  if (!c.optimiseFrom.empty())
    body += cat("optimise-from ", c.optimiseFrom, "\n");
  for (const TrustedFact &f : c.trustedFacts)
    body +=
        cat("trusted fact ", f.kind, " ", f.line, ":", f.column, " ",
            (f.subject.empty() ? "-" : f.subject), " in ", f.function, " by ",
            joinList(f.goals), " rests on ", joinList(f.items), "\n");
  if (c.init) {
    std::string list;
    for (const std::string &m : c.init->after)
      list += (list.empty() ? "" : ",") + m;
    // A type is one word on the line: `my_err u8` is `my_err_u8`.
    std::string type = c.init->error.empty() ? "-" : c.init->error;
    std::replace(type.begin(), type.end(), ' ', '_');
    body +=
        cat("init after ", (list.empty() ? "-" : list), " error ", type, "\n");
  }
  if (!c.manifest.empty())
    body += manifestLine(c.manifest, c.manifestChecked);
  if (!c.signer.empty())
    body += cat("signer ", c.signer, "\n");
  // One line each, so a newline in a claim would end it early.
  for (const Unproved &u : c.unproved) {
    std::string claim = u.claim;
    std::replace(claim.begin(), claim.end(), '\n', ' ');
    body += cat("trusted unproved ", u.line, ":", u.column, " in ", u.function,
                ": ", claim, "\n");
  }
  for (const StackUse &s : c.stacks)
    body += s.limit ? cat("stack ", s.bytes, " of ", *s.limit, " in ",
                          s.function, "\n")
                    : cat("stack frame ", s.bytes, " in ", s.function, "\n");
  for (const Derived &d : c.derived)
    body += cat("derived ", d.function, " ", d.param, " ", d.name,
                d.kept ? " kept\n" : " lent\n");
  for (const Derived &d : c.relies)
    body += cat("relies ", d.function, " ", d.param, " ", d.name, "\n");
  std::string out(kMagic, 4);
  putU32(out, kFormat);
  putU32(out, uint32_t(body.size()));
  return out + body;
}

// `stack 96 of 512 in f` or `stack frame 48 in f`, whose first two words
// after `stack` are read. A generic instance's name has spaces.
static bool readStack(std::istringstream &words, const std::string &first,
                      const std::string &second, Certificate &c) {
  auto number = [](const std::string &w, uint64_t &out) {
    return !llvm::StringRef(w).getAsInteger(10, out);
  };
  StackUse s;
  std::string in;
  if (first == "frame") {
    if (!number(second, s.bytes))
      return false;
  } else {
    std::string most;
    uint64_t limit = 0;
    if (!number(first, s.bytes) || second != "of" || !(words >> most) ||
        !number(most, limit))
      return false;
    s.limit = limit;
  }
  if (!(words >> in) || in != "in" ||
      !std::getline(words >> std::ws, s.function))
    return false;
  c.stacks.push_back(std::move(s));
  return true;
}

// `derived f 0 x lent` or `relies f 0 x`, whose first three words are read.
static bool readDerived(std::istringstream &words, bool relies,
                        const std::string &function, const std::string &param,
                        Certificate &c) {
  Derived d;
  d.function = function;
  std::string how, extra;
  if (function.empty() || llvm::StringRef(param).getAsInteger(10, d.param) ||
      !(words >> d.name) || (!relies && !(words >> how)) || (words >> extra) ||
      (!relies && how != "kept" && how != "lent"))
    return false;
  d.kept = how == "kept";
  (relies ? c.relies : c.derived).push_back(std::move(d));
  return true;
}

std::optional<Certificate> decode(std::string_view bytes, std::string &error) {
  if (bytes.size() < kHeader || bytes.substr(0, 4) != kMagic) {
    error = "not a Pia certificate";
    return std::nullopt;
  }
  uint32_t format = getU32(bytes, 4);
  if (format < 1 || format > kFormat) {
    error =
        cat("certificate format ", format,
            " is not supported (this tool reads formats 1 to ", kFormat, ")");
    return std::nullopt;
  }
  uint32_t size = getU32(bytes, 8);
  if (bytes.size() < kHeader + size) {
    error = "the certificate is truncated";
    return std::nullopt;
  }
  Certificate c;
  std::istringstream lines(std::string(bytes.substr(kHeader, size)));
  std::string line;
  bool sawModule = false, flagged = false;
  while (std::getline(lines, line)) {
    std::istringstream words(line);
    std::string kind, name, hash;
    words >> kind >> name >> hash;
    if (kind == "module" && !sawModule) {
      c.module = name;
      sawModule = true;
    } else if (kind == "abi" && format >= 3 && c.abi == 0 &&
               readAbi(name, hash, c)) {
      continue;
    } else if (kind == "prover" && format >= 3 && name == "piac" &&
               !hash.empty() && c.prover.empty()) {
      c.prover = hash;
    } else if (kind == "solver" && format >= 3 && !name.empty() &&
               !hash.empty()) {
      c.solvers.push_back({name, hash});
    } else if (kind == "engines" && format >= 3 && !name.empty() &&
               hash.empty() && !c.engines) {
      c.engines.emplace();
      if (name != "-")
        for (llvm::StringRef e : llvm::split(name, ','))
          c.engines->push_back(e.str());
    } else if ((kind == "provides" || kind == "requires") &&
               hash.size() == 64) {
      (kind == "provides" ? c.provides : c.requires_).push_back({name, hash});
    } else if (kind == "optimise-from" && format >= 4 &&
               (name == "proved" || name == "trusted") && hash.empty() &&
               c.optimiseFrom.empty()) {
      c.optimiseFrom = name;
    } else if (kind == "flags" && format >= 5 && name == "allowed_unproved" &&
               hash.empty() && !flagged) {
      flagged = true;
    } else if (kind == "trusted" && name == "unproved" && format >= 5 &&
               readUnproved(words, hash, c)) {
      continue;
    } else if (kind == "trusted" && name == "fact" && format >= 4 &&
               readTrustedFact(words, hash, c)) {
      continue;
    } else if (kind == "trusted" && format >= 2 &&
               readTrusted(words, name, hash, c)) {
      continue;
    } else if (kind == "init" && format >= 6 && name == "after" &&
               !hash.empty() && !c.init) {
      std::string errorWord, type;
      words >> errorWord >> type;
      if (errorWord != "error" || type.empty()) {
        error = cat("the certificate has a malformed line: '", line, "'");
        return std::nullopt;
      }
      c.init.emplace();
      if (hash != "-")
        for (llvm::StringRef m : llvm::split(hash, ','))
          c.init->after.push_back(m.str());
      if (type != "-")
        c.init->error = type;
    } else if (kind == "manifest" && format >= 7 &&
               (name == "pending" || name == "checked") && hash.size() == 64 &&
               c.manifest.empty()) {
      c.manifest = hash;
      c.manifestChecked = name == "checked";
    } else if (kind == "signer" && format >= 8 && name.size() == 64 &&
               name.find_first_not_of("0123456789abcdef") ==
                   std::string::npos &&
               hash.empty() && !c.manifest.empty() && c.signer.empty()) {
      c.signer = name;
    } else if (kind == "stack" && format >= 11 &&
               readStack(words, name, hash, c)) {
      continue;
    } else if ((kind == "derived" || kind == "relies") && format >= 12 &&
               readDerived(words, kind == "relies", name, hash, c)) {
      continue;
    } else if (kind == "proved" && name == "lean" && format >= 3 &&
               readLean(words, hash, c)) {
      continue;
    } else if (kind == "refines" && format >= 9 &&
               readRefines(words, name, hash, c)) {
      continue;
    } else if (kind == "tested" && format >= 10 &&
               readTested(words, name, hash, c)) {
      continue;
    } else if (kind == "pinned" && format >= 8 && !hash.empty() &&
               !c.lean.empty() && c.lean.back().name == name) {
      // The term is the rest of the line, since it may hold spaces.
      std::string term;
      std::getline(words >> std::ws, term);
      if (term.empty()) {
        error = cat("the certificate has a malformed line: '", line, "'");
        return std::nullopt;
      }
      c.lean.back().pins.emplace_back(hash, term);
    } else {
      error = cat("the certificate has a malformed line: '", line, "'");
      return std::nullopt;
    }
  }
  if (!sawModule) {
    error = "the certificate names no module";
    return std::nullopt;
  }
  // The flag says what the lines say, so neither can hide the other.
  if (flagged != c.allowedUnproved()) {
    error = flagged ? "the certificate is flagged allowed_unproved but lists "
                      "no unproved obligation"
                    : "the certificate lists unproved obligations but is not "
                      "flagged allowed_unproved";
    return std::nullopt;
  }
  return c;
}

Read readObject(const std::string &path) {
  Read r;
  llvm::Expected<llvm::object::OwningBinary<llvm::object::ObjectFile>> file =
      llvm::object::ObjectFile::createObjectFile(path);
  if (!file) {
    r.error = llvm::toString(file.takeError());
    return r;
  }
  for (const llvm::object::SectionRef &s : file->getBinary()->sections()) {
    llvm::Expected<llvm::StringRef> name = s.getName();
    if (!name) {
      llvm::consumeError(name.takeError());
      continue;
    }
    if (!isCertSection(*name))
      continue;
    llvm::Expected<llvm::StringRef> contents = s.getContents();
    if (!contents) {
      r.error = llvm::toString(contents.takeError());
      return r;
    }
    r.cert = decode(*contents, r.error);
    return r;
  }
  return r;
}

std::vector<std::string>
checkLink(const std::vector<std::pair<std::string, Certificate>> &objects) {
  std::vector<std::string> problems;
  // Every object must be for the same ABI and target. The first object
  // with an ABI version is the one the others are compared with, so the
  // message names a pair of objects that disagree.
  const std::pair<std::string, Certificate> *first = nullptr;
  for (const auto &object : objects) {
    const auto &[path, cert] = object;
    if (cert.abi == 0) {
      problems.push_back(
          cat("'", path,
              "' records no Pia ABI version, so it was built by a "
              "piac older than certificate format 3: compile it "
              "again"));
      continue;
    }
    if (!first) {
      first = &object;
      continue;
    }
    if (cert.abi != first->second.abi)
      problems.push_back(cat("'", path, "' was built for Pia ABI ", cert.abi,
                             ", but '", first->first, "' for Pia ABI ",
                             first->second.abi,
                             ": compile them with the same piac"));
    else if (cert.target != first->second.target)
      problems.push_back(cat("'", path, "' was built for ", cert.target,
                             ", but '", first->first, "' for ",
                             first->second.target));
  }
  // An object compiled before its goals were solved is linked only once
  // a signed proof of each was found (ADR 0115, amendment 1).
  for (const auto &[path, cert] : objects)
    if (!cert.manifest.empty() && !cert.manifestChecked)
      problems.push_back(cat("'", path,
                             "' was compiled before its goals were proved, and "
                             "no proof of them was checked: run piac "
                             "--check-proofs on it"));
  // Each interface, by name, the hash provided and the object providing it.
  std::map<std::string, std::pair<std::string, std::string>> provided;
  for (const auto &[path, cert] : objects)
    for (const Interface &i : cert.provides) {
      auto [it, fresh] = provided.emplace(i.name, std::pair{i.hash, path});
      if (!fresh && it->second.first != i.hash)
        problems.push_back(cat("'", it->second.second, "' and '", path,
                               "' both provide '", i.name,
                               "', with different hashes"));
    }
  for (const auto &[path, cert] : objects)
    for (const Interface &i : cert.requires_) {
      auto it = provided.find(i.name);
      if (it == provided.end()) {
        problems.push_back(cat("'", path, "' imports '", i.name,
                               "', which no object provides"));
        continue;
      }
      if (it->second.first != i.hash)
        problems.push_back(
            cat("'", path, "' was proved against '", i.name, "' ",
                i.hash.substr(0, 12), "..., but '", it->second.second,
                "' provides ", it->second.first.substr(0, 12),
                "...: the interface changed, so prove and compile '", path,
                "' again"));
    }
  // What a module was accepted by that is in no interface's hash. Overloads
  // share a name, and a mark that says the most of them.
  std::map<std::pair<std::string, unsigned>, bool> kept;
  for (const auto &[path, cert] : objects)
    for (const Derived &d : cert.derived)
      kept[{d.function, d.param}] |= d.kept;
  for (const auto &[path, cert] : objects)
    for (const Derived &d : cert.relies) {
      auto it = kept.find({d.function, d.param});
      if (it == kept.end() || it->second)
        problems.push_back(cat("'", path, "' was accepted because a call of '",
                               d.function, "' did not keep '", d.name,
                               "', and now it may: prove and compile '", path,
                               "' again"));
    }
  return problems;
}

} // namespace pia::cert
