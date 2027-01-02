#include "verify/GoalFile.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdlib>
#include <thread>

#include "sign/Sign.h"
#include "support/Frame.h"
#include "verify/Workers.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/Compression.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/PrettyStackTrace.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::verify::solve {

namespace {

constexpr llvm::StringLiteral kGoalHeader = "pia-goal 1";
// What starts a verdict and a manifest: a name, a zero and the format.
constexpr std::string_view kVerdictMagic{"PIAVRD\0\1", 8};
constexpr std::string_view kManifestMagic{"PIAMAN\0\1", 8};
constexpr std::size_t kHashBytes = 32;
constexpr unsigned kAnswers = 3; // the values of Answer
// What a verdict is signed as (ADR 0111, section 10.2).
constexpr llvm::StringLiteral kVerdictKind = "pia-verdict";
// A packed goal file: this line, then the zstd frame of the text.
constexpr llvm::StringLiteral kPackedHeader = "pia-goal-zstd 1 ";
// zstd's level: 3 is its default, and the files are mostly one assertion
// repeated (#1318, #1320), so a higher level buys little.
constexpr int kPackLevel = 3;

struct Writer {
  std::string out;
  llvm::raw_string_ostream os{out};

  void line(llvm::StringRef key, llvm::StringRef value) {
    os << key << " " << value << "\n";
  }
  void number(llvm::StringRef key, unsigned long long v) {
    os << key << " " << v << "\n";
  }
  // Text that may hold anything, newlines included.
  void blob(llvm::StringRef key, llvm::StringRef text) {
    os << key << " " << text.size() << "\n" << text << "\n";
  }
};

llvm::StringRef sortName(Sort s) {
  switch (s) {
  case Sort::BitVector:
    return "bv";
  case Sort::Bool:
    return "bool";
  case Sort::Int:
    return "int";
  case Sort::Real:
    return "real";
  case Sort::Uninterpreted:
    return "sort";
  case Sort::F32:
    return "f32";
  case Sort::F64:
    return "f64";
  }
  return "bv";
}

std::optional<Sort> sortOf(llvm::StringRef name) {
  for (Sort s : {Sort::BitVector, Sort::Bool, Sort::Int, Sort::Real,
                 Sort::Uninterpreted, Sort::F32, Sort::F64})
    if (sortName(s) == name)
      return s;
  return std::nullopt;
}

llvm::StringRef fplName(presburger::Result::Kind k) {
  switch (k) {
  case presburger::Result::Kind::Proved:
    return "proved";
  case presburger::Result::Kind::Open:
    return "open";
  case presburger::Result::Kind::Outside:
    return "outside";
  }
  return "outside";
}

void writeQuery(Writer &w, llvm::StringRef part, const Query &q,
                const std::string &script) {
  w.line("query", part);
  w.blob("script", script);
  w.blob("plain", q.plain);
  if (!q.defined.empty())
    w.blob("defined", q.defined);
  for (const Symbol &s : q.symbols)
    w.line("symbol", (sortName(s.sort) + " " + s.exported).str());
  w.number("truncated", q.truncated);
  w.number("generic", q.genericProof);
  for (const std::string &a : q.axioms)
    w.blob("axiom", a);
  for (const std::string &a : q.assumes)
    w.blob("assume", a);
  for (const auto &[i, name] : q.axiomAsserts)
    w.blob(("axiom-assert " + llvm::Twine(i)).str(), name);
  for (const auto &[i, name] : q.premiseAsserts)
    w.blob(("premise-assert " + llvm::Twine(i)).str(), name);
  w.number("asserts", q.asserts);
  w.line("fpl", fplName(q.fpl.kind));
  if (q.fplProblem)
    w.blob("fpl-problem", presburger::serialize(*q.fplProblem));
  w.line("end", part);
}

// Reads writeGoal()'s lines back.
struct Reader {
  llvm::StringRef rest;
  bool ok = true;

  // The next line's key and value, or an empty key at the end.
  std::pair<llvm::StringRef, llvm::StringRef> next() {
    if (rest.empty())
      return {"", ""};
    auto [line, after] = rest.split('\n');
    rest = after;
    return line.split(' ');
  }
  // The bytes of a blob whose length is `value`.
  std::string blob(llvm::StringRef value) {
    size_t n = 0;
    if (value.getAsInteger(10, n) || rest.size() < n + 1 || rest[n] != '\n') {
      ok = false;
      return "";
    }
    std::string text = rest.take_front(n).str();
    rest = rest.drop_front(n + 1);
    return text;
  }
  template <typename T> T number(llvm::StringRef value) {
    T v{};
    if (value.getAsInteger(10, v))
      ok = false;
    return v;
  }
};

bool readQuery(Reader &r, llvm::StringRef part, GoalFile::Part &out) {
  Query &q = out.query;
  for (;;) {
    auto [key, value] = r.next();
    if (!r.ok || key.empty())
      return false;
    if (key == "end")
      return value == part;
    if (key == "script")
      out.script = r.blob(value);
    else if (key == "plain")
      q.plain = r.blob(value);
    else if (key == "defined")
      q.defined = r.blob(value);
    else if (key == "symbol") {
      auto [sort, name] = value.split(' ');
      std::optional<Sort> s = sortOf(sort);
      if (!s)
        return false;
      q.symbols.push_back({name.str(), *s});
    } else if (key == "truncated")
      q.truncated = r.number<unsigned>(value);
    else if (key == "generic")
      q.genericProof = r.number<unsigned>(value);
    else if (key == "axiom")
      q.axioms.push_back(r.blob(value));
    else if (key == "assume")
      q.assumes.push_back(r.blob(value));
    else if (key == "axiom-assert" || key == "premise-assert") {
      auto [index, length] = value.split(' ');
      unsigned i = r.number<unsigned>(index);
      (key == "axiom-assert" ? q.axiomAsserts : q.premiseAsserts)[i] =
          r.blob(length);
    } else if (key == "asserts")
      q.asserts = r.number<unsigned>(value);
    else if (key == "fpl") {
      if (value == "proved")
        q.fpl.kind = presburger::Result::Kind::Proved;
      else if (value == "open")
        q.fpl.kind = presburger::Result::Kind::Open;
      else if (value == "outside")
        q.fpl.kind = presburger::Result::Kind::Outside;
      else
        return false;
    } else if (key == "fpl-problem") {
      q.fplProblem = presburger::deserialize(r.blob(value));
      if (!q.fplProblem)
        return false;
    } else
      return false;
    if (!r.ok)
      return false;
  }
}

llvm::StringRef sliceName(Options::Slice s) {
  return s == Options::Slice::On    ? "on"
         : s == Options::Slice::Off ? "off"
                                    : "auto";
}

} // namespace

Goal GoalFile::view() const {
  Goal g;
  g.encoded = encoded;
  g.query = &main.query;
  g.script = &main.script;
  g.width = width;
  g.autoSlice = autoSlice;
  if (fallback) {
    g.fallback = &fallback->query;
    g.fallbackScript = &fallback->script;
  }
  if (witness) {
    g.witness = &witness->query;
    g.witnessScript = &witness->script;
    g.witnessWidth = witnessWidth;
  }
  g.strategy = strategy;
  return g;
}

namespace {
void writeOptions(Writer &w, const Options &options) {
  w.number("rlimit", options.rlimit);
  w.line("slice", sliceName(options.slice));
  w.number("track-axioms", options.trackAxioms);
  w.number("int-blast", options.intBlast);
  w.number("presburger-check", options.presburgerCheck);
}
} // namespace

std::string optionsText(const Options &options) {
  Writer w;
  writeOptions(w, options);
  return w.out;
}

std::string writeGoal(const Goal &goal, const Options &options) {
  Writer w;
  w.os << kGoalHeader << "\n";
  writeOptions(w, options);
  w.number("encoded", goal.encoded);
  w.number("width", goal.width);
  w.number("auto-slice", goal.autoSlice);
  w.blob("strategy", goal.strategy);
  if (goal.encoded) {
    writeQuery(w, "main", *goal.query, *goal.script);
    if (goal.fallback)
      writeQuery(w, "fallback", *goal.fallback, *goal.fallbackScript);
    if (goal.witness) {
      w.number("witness-width", goal.witnessWidth);
      writeQuery(w, "witness", *goal.witness, *goal.witnessScript);
    }
  }
  return std::move(w.out);
}

std::string packGoal(llvm::StringRef text) {
  if (!llvm::compression::zstd::isAvailable())
    return text.str();
  llvm::SmallVector<uint8_t, 0> packed;
  // Long-distance matching finds the plain query, which repeats the script
  // a whole query later.
  llvm::compression::zstd::compress(llvm::arrayRefFromStringRef(text), packed,
                                    kPackLevel, /*EnableLdm=*/true);
  std::string out = (kPackedHeader + llvm::Twine(text.size()) + "\n").str();
  out.append(packed.begin(), packed.end());
  return out;
}

std::optional<std::string> unpackGoal(llvm::StringRef bytes) {
  if (!bytes.consume_front(kPackedHeader))
    return bytes.str();
  auto [size, frame] = bytes.split('\n');
  size_t n = 0;
  if (size.getAsInteger(10, n) || !llvm::compression::zstd::isAvailable())
    return std::nullopt;
  llvm::SmallVector<uint8_t, 0> text;
  if (llvm::Error e = llvm::compression::zstd::decompress(
          llvm::arrayRefFromStringRef(frame), text, n)) {
    llvm::consumeError(std::move(e));
    return std::nullopt;
  }
  if (text.size() != n)
    return std::nullopt;
  return std::string(text.begin(), text.end());
}

std::optional<GoalFile> readGoal(llvm::StringRef bytes) {
  std::optional<std::string> unpacked = unpackGoal(bytes);
  if (!unpacked)
    return std::nullopt;
  llvm::StringRef text = *unpacked;
  Reader r{text};
  if (!r.rest.consume_front(kGoalHeader) || !r.rest.consume_front("\n"))
    return std::nullopt;
  GoalFile g;
  for (;;) {
    auto [key, value] = r.next();
    if (!r.ok)
      return std::nullopt;
    if (key.empty())
      break;
    if (key == "rlimit")
      g.options.rlimit = r.number<unsigned>(value);
    else if (key == "slice") {
      if (value != "on" && value != "off" && value != "auto")
        return std::nullopt;
      g.options.slice = value == "on"    ? Options::Slice::On
                        : value == "off" ? Options::Slice::Off
                                         : Options::Slice::Auto;
    } else if (key == "track-axioms")
      g.options.trackAxioms = r.number<unsigned>(value);
    else if (key == "int-blast")
      g.options.intBlast = r.number<unsigned>(value);
    else if (key == "presburger-check")
      g.options.presburgerCheck = r.number<unsigned>(value);
    else if (key == "encoded")
      g.encoded = r.number<unsigned>(value);
    else if (key == "width")
      g.width = r.number<unsigned>(value);
    else if (key == "auto-slice")
      g.autoSlice = r.number<unsigned>(value);
    else if (key == "strategy")
      g.strategy = r.blob(value);
    else if (key == "witness-width")
      g.witnessWidth = r.number<unsigned>(value);
    else if (key == "query") {
      GoalFile::Part part;
      if (!readQuery(r, value, part))
        return std::nullopt;
      if (value == "main")
        g.main = std::move(part);
      else if (value == "fallback")
        g.fallback = std::move(part);
      else if (value == "witness")
        g.witness = std::move(part);
      else
        return std::nullopt;
    } else
      return std::nullopt;
    if (!r.ok)
      return std::nullopt;
  }
  return g;
}

namespace {

// A SHA-256 is 64 lowercase hex digits in memory and 32 bytes in a file.
bool putHash(std::string &out, llvm::StringRef hex) {
  std::array<std::uint8_t, kHashBytes> bytes;
  if (!sign::fromHex(hex, bytes.data(), bytes.size()))
    return false;
  out.append(bytes.begin(), bytes.end());
  return true;
}
std::string readHash(frame::Reader &r) {
  std::string_view bytes = r.bytes(kHashBytes);
  return sign::toHex(reinterpret_cast<const std::uint8_t *>(bytes.data()),
                     bytes.size());
}

// A list is its length, then its fields.
void putList(std::string &out, const std::vector<std::string> &list) {
  frame::putU32(out, list.size());
  for (const std::string &item : list)
    frame::putField(out, item);
}
std::vector<std::string> readList(frame::Reader &r) {
  std::vector<std::string> list;
  // The count is not trusted to size anything: the bytes run out first.
  for (std::uint32_t n = r.u32(); r.ok && n; --n)
    list.emplace_back(r.field());
  return list;
}

} // namespace

std::string writeVerdict(const Verdict &v, llvm::StringRef signature,
                         llvm::StringRef goalHash) {
  std::string out(kVerdictMagic);
  if (!putHash(out, goalHash) || !putHash(out, signature))
    return {};
  frame::putFlag(out, v.proved);
  frame::putField(out, v.method);
  frame::putU64(out, v.cost);
  frame::putU64(out, v.clauses);
  putList(out, v.axiomsUsed);
  frame::putFlag(out, v.fallback);
  frame::putInt(out, static_cast<std::uint64_t>(v.answer), 1);
  frame::putFlag(out, v.undecided);
  frame::putFlag(out, v.ownAxioms);
  frame::putFlag(out, v.withoutAxioms);
  putList(out, v.values);
  return out;
}

namespace {

// Writes `text` to `path` through a unique file renamed into place.
bool writeAtomically(const std::string &path, llvm::StringRef text) {
  llvm::SmallString<256> tmp;
  int fd;
  if (llvm::sys::fs::createUniqueFile(path + ".%%%%%%%%.tmp", fd, tmp))
    return false;
  {
    llvm::raw_fd_ostream os(fd, /*shouldClose=*/true);
    os << text;
  }
  if (llvm::sys::fs::rename(tmp, path)) {
    llvm::sys::fs::remove(tmp);
    return false;
  }
  return true;
}

// A verdict that depends on the machine: the solver gave up because the
// wall clock ran out, not because the rlimit did.
bool timedOut(const Verdict &v) {
  if (v.proved)
    return false;
  llvm::StringRef m(v.method);
  return m.starts_with("the solver gave up") &&
         (m.contains("timeout") || m.contains("canceled"));
}

} // namespace

std::optional<VerdictFile> readVerdict(llvm::StringRef bytes) {
  frame::Reader r{bytes};
  if (!r.magic(kVerdictMagic))
    return std::nullopt;
  VerdictFile f;
  Verdict &v = f.verdict;
  f.goal = readHash(r);
  f.solver = readHash(r);
  v.proved = r.flag();
  v.method = r.field();
  v.cost = r.u64();
  v.clauses = r.u64();
  v.axiomsUsed = readList(r);
  v.fallback = r.flag();
  v.answer = static_cast<Answer>(r.choice(kAnswers));
  v.undecided = r.flag();
  v.ownAxioms = r.flag();
  v.withoutAxioms = r.flag();
  v.values = readList(r);
  if (!r.done())
    return std::nullopt;
  return f;
}

std::optional<Verdict>
trustedVerdict(llvm::StringRef dir, llvm::StringRef goalHash,
               llvm::StringRef solverSignature,
               const std::vector<sign::PublicKey> &keys) {
  if (keys.empty())
    return std::nullopt;
  llvm::SmallString<256> path(dir);
  llvm::sys::path::append(path, goalHash + ".verdict");
  auto buf = llvm::MemoryBuffer::getFile(path, /*IsText=*/false,
                                         /*RequiresNullTerminator=*/false);
  if (!buf)
    return std::nullopt;
  llvm::StringRef bytes = (*buf)->getBuffer();
  std::optional<std::string_view> text = sign::unseal(
      kVerdictKind, std::string_view(bytes.data(), bytes.size()), keys);
  if (!text)
    return std::nullopt;
  std::optional<VerdictFile> f =
      readVerdict(llvm::StringRef(text->data(), text->size()));
  // The verdict must be for this goal, by this solver (C2, C3).
  if (!f || f->goal != goalHash || f->solver != solverSignature)
    return std::nullopt;
  return std::move(f->verdict);
}

std::string writeManifest(const Manifest &m) {
  std::string out(kManifestMagic);
  if (!putHash(out, m.compiler) || !putHash(out, m.solver))
    return {};
  frame::putField(out, m.options);
  frame::putU32(out, m.goals.size());
  // std::map: the goals in one order, whatever order they were encoded in.
  for (const auto &[key, e] : m.goals) {
    frame::putField(out, key);
    if (!putHash(out, e.goal))
      return {};
    putList(out, e.axioms);
    putList(out, e.premises);
    frame::putFlag(out, e.fallbackAxioms.has_value());
    if (e.fallbackAxioms)
      putList(out, *e.fallbackAxioms);
  }
  return out;
}

std::optional<Manifest> readManifest(llvm::StringRef bytes) {
  frame::Reader r{bytes};
  if (!r.magic(kManifestMagic))
    return std::nullopt;
  Manifest m;
  m.compiler = readHash(r);
  m.solver = readHash(r);
  m.options = r.field();
  for (std::uint32_t n = r.u32(); r.ok && n; --n) {
    std::string key(r.field());
    // Each key comes after the one before it, so the goals have one order
    // and no key is listed twice.
    if (!m.goals.empty() && key <= m.goals.rbegin()->first)
      return std::nullopt;
    Manifest::Entry e;
    e.goal = readHash(r);
    e.axioms = readList(r);
    e.premises = readList(r);
    if (r.flag())
      e.fallbackAxioms = readList(r);
    m.goals.emplace_hint(m.goals.end(), std::move(key), std::move(e));
  }
  if (!r.done())
    return std::nullopt;
  return m;
}

int solveGoalFiles(llvm::StringRef tool, const std::vector<std::string> &inputs,
                   const std::string &outDir, unsigned jobs, unsigned timeoutMs,
                   llvm::StringRef signature, const sign::SecretKey *key) {
  std::vector<std::string> files;
  for (const std::string &in : inputs) {
    if (!llvm::sys::fs::is_directory(in)) {
      files.push_back(in);
      continue;
    }
    std::error_code ec;
    for (llvm::sys::fs::directory_iterator it(in, ec), end; !ec && it != end;
         it.increment(ec))
      if (llvm::sys::path::extension(it->path()) == ".goal")
        files.push_back(it->path());
    if (ec) {
      llvm::errs() << tool << ": " << in << ": " << ec.message() << "\n";
      return 2;
    }
  }
  // Sorted, so the messages come in the same order on every run.
  std::sort(files.begin(), files.end());
  if (std::error_code ec = llvm::sys::fs::create_directories(outDir)) {
    llvm::errs() << tool << ": " << outDir << ": " << ec.message() << "\n";
    return 2;
  }
  std::vector<int> status(files.size(), 0);
  std::vector<std::string> messages(files.size());
  std::atomic<size_t> next{0};
  auto worker = [&] {
    for (size_t i; (i = next.fetch_add(1)) < files.size();) {
      const llvm::PrettyStackTraceString trace(files[i].c_str());
      auto buf = llvm::MemoryBuffer::getFile(files[i], /*IsText=*/false,
                                             /*RequiresNullTerminator=*/false);
      std::optional<GoalFile> goal;
      if (buf)
        goal = readGoal((*buf)->getBuffer());
      if (!goal) {
        status[i] = 2;
        messages[i] = files[i] + ": not a goal file";
        continue;
      }
      Options options = goal->options;
      options.timeoutMs = timeoutMs;
      options.reportCost = true;
      options.signature = signature.str();
      Verdict v;
      Stats stats;
      solveStaged(goal->view(), options, v, stats);
      if (timedOut(v)) {
        status[i] = 1;
        messages[i] = files[i] + ": stopped by the wall-clock timeout, so it "
                                 "has no verdict; raise --solver-timeout";
        continue;
      }
      llvm::SmallString<256> out(outDir);
      llvm::sys::path::append(out,
                              llvm::sys::path::stem(files[i]) + ".verdict");
      std::string text =
          writeVerdict(v, signature, sha256((*buf)->getBuffer()));
      if (key) {
        std::optional<std::string> sealed =
            sign::seal(kVerdictKind, text, *key);
        if (!sealed) {
          status[i] = 2;
          messages[i] = files[i] + ": the verdict could not be signed";
          continue;
        }
        text = std::move(*sealed);
      }
      if (text.empty() || !writeAtomically(std::string(out), text)) {
        status[i] = 2;
        messages[i] = std::string(out) + ": cannot be written";
      }
    }
  };
  unsigned threads =
      jobs ? jobs : std::max(1u, std::thread::hardware_concurrency());
  threads = std::max<size_t>(1, std::min<size_t>(threads, files.size()));
  runWorkers(threads, /*here=*/false, worker);
  int result = 0;
  for (size_t i = 0; i < files.size(); ++i) {
    if (!messages[i].empty())
      llvm::errs() << tool << ": " << messages[i] << "\n";
    result = std::max(result, status[i]);
  }
  return result;
}

namespace {

// What --show prints for a verdict and for a manifest: a name, then lines
// as in a goal file. Nothing reads it back.
std::string verdictText(const VerdictFile &f) {
  const Verdict &v = f.verdict;
  Writer w;
  w.os << "pia-verdict\n";
  w.line("goal", f.goal);
  w.line("solver", f.solver);
  w.line("result", v.proved ? "proved" : "failed");
  w.blob("method", v.method);
  w.number("cost", v.cost);
  w.number("clauses", v.clauses);
  for (const std::string &a : v.axiomsUsed)
    w.blob("axiom-used", a);
  w.number("fallback", v.fallback);
  w.line("answer", v.answer == Answer::Witness    ? "witness"
                   : v.answer == Answer::Fallback ? "fallback"
                                                  : "goal");
  w.number("undecided", v.undecided);
  w.number("own-axioms", v.ownAxioms);
  w.number("without-axioms", v.withoutAxioms);
  for (const std::string &value : v.values)
    w.blob("value", value);
  return std::move(w.out);
}

std::string manifestText(const Manifest &m) {
  Writer w;
  w.os << "pia-manifest\n";
  w.line("compiler", m.compiler);
  w.line("solver", m.solver);
  w.blob("options", m.options);
  for (const auto &[key, e] : m.goals) {
    w.blob("key", key);
    w.line("goal", e.goal);
    for (const std::string &a : e.axioms)
      w.blob("axiom", a);
    for (const std::string &p : e.premises)
      w.blob("premise", p);
    if (e.fallbackAxioms) {
      w.os << "fallback\n";
      for (const std::string &a : *e.fallbackAxioms)
        w.blob("fallback-axiom", a);
    }
  }
  return std::move(w.out);
}

// The text of a goal file, a verdict or a manifest, sealed or not; null for
// anything else. A seal's key is named, not checked: showing a file trusts
// nothing in it.
std::optional<std::string> fileText(llvm::StringRef bytes) {
  std::optional<sign::Sealed> sealed = sign::readSeal(bytes);
  if (sealed)
    bytes = sealed->statement;
  std::optional<std::string> text;
  if (std::optional<VerdictFile> f = readVerdict(bytes))
    text = verdictText(*f);
  else if (std::optional<Manifest> m = readManifest(bytes))
    text = manifestText(*m);
  else if (!sealed && (text = unpackGoal(bytes)) &&
           !llvm::StringRef(*text).starts_with(kGoalHeader))
    text.reset(); // unpackGoal() hands back what is not packed as it is
  if (text && sealed)
    text->append("signed-by ").append(sealed->keyId).append("\n");
  return text;
}

} // namespace

int showGoalFiles(llvm::StringRef tool,
                  const std::vector<std::string> &inputs) {
  if (inputs.empty())
    return 2;
  for (const std::string &input : inputs) {
    auto buf = llvm::MemoryBuffer::getFile(input, /*IsText=*/false,
                                           /*RequiresNullTerminator=*/false);
    std::optional<std::string> text;
    if (buf)
      text = fileText((*buf)->getBuffer());
    if (!text) {
      llvm::errs() << tool << ": cannot read " << input << "\n";
      return 2;
    }
    llvm::outs() << *text;
  }
  return 0;
}

int solveCommand(llvm::StringRef tool, const std::vector<std::string> &args,
                 llvm::StringRef signature) {
  std::vector<std::string> inputs;
  std::string outDir;
  unsigned jobs = 0, timeoutMs = 600000;
  bool show = false;
  std::string signer;
  auto number = [](llvm::StringRef text, unsigned &out) {
    return !text.getAsInteger(10, out) && out > 0;
  };
  for (size_t i = 0; i < args.size(); ++i) {
    llvm::StringRef arg = args[i];
    if (arg == "-o" && i + 1 < args.size())
      outDir = args[++i];
    else if (arg.consume_front("--jobs=")) {
      if (!number(arg, jobs))
        return 2;
    } else if (arg.consume_front("--solver-timeout=")) {
      if (!number(arg, timeoutMs))
        return 2;
    } else if (arg.consume_front("--signer="))
      signer = arg.str();
    else if (arg == "--show")
      show = true;
    else if (arg.starts_with("-"))
      return 2;
    else
      inputs.push_back(arg.str());
  }
  if (show)
    return showGoalFiles(tool, inputs);
  if (outDir.empty() || inputs.empty())
    return 2;
  // The builder's key comes from the environment, never the command line
  // or a file in the build's inputs, so it is in no action's key; the
  // command names the key it expects, so a rotation changes the action.
  // Told to sign without the key, nothing is solved: an unsigned verdict
  // must not be cached where a signed one is expected.
  std::optional<sign::SecretKey> key;
  if (!signer.empty() && !(key = builderKey(tool, signer)))
    return 2;
  return solveGoalFiles(tool, inputs, outDir, jobs, timeoutMs, signature,
                        key ? &*key : nullptr);
}

std::optional<sign::SecretKey> builderKey(llvm::StringRef tool,
                                          llvm::StringRef signer) {
  std::optional<sign::SecretKey> key;
  if (const char *text = std::getenv(kBuilderKeyVariable))
    key = sign::SecretKey::read(text);
  if (!key) {
    llvm::errs() << tool << ": --signer=" << signer << " needs the key in "
                 << kBuilderKeyVariable << "\n";
    return std::nullopt;
  }
  if (key->publicKey().id() != signer) {
    llvm::errs() << tool << ": " << kBuilderKeyVariable << " holds key "
                 << key->publicKey().id() << ", not " << signer << "\n";
    return std::nullopt;
  }
  return key;
}

std::string sha256(llvm::StringRef bytes) {
  llvm::SHA256 h;
  h.update(bytes);
  std::array<uint8_t, 32> digest = h.final();
  return llvm::toHex(digest, /*LowerCase=*/true);
}

ProofCheck checkProofs(llvm::StringRef bytes, llvm::StringRef proofsDir,
                       llvm::StringRef compilerHash,
                       llvm::StringRef solverSignature,
                       const std::vector<sign::PublicKey> &keys) {
  ProofCheck out;
  std::optional<std::string_view> text = sign::unseal(
      kManifestKind, std::string_view(bytes.data(), bytes.size()), keys);
  if (!text) {
    out.error = "the manifest is not sealed by a builder key piac trusts";
    return out;
  }
  std::optional<Manifest> m =
      readManifest(llvm::StringRef(text->data(), text->size()));
  if (!m) {
    out.error = "the manifest cannot be read";
    return out;
  }
  if (m->compiler != compilerHash) {
    out.error = "the manifest was written by another piac";
    return out;
  }
  if (m->solver != solverSignature) {
    out.error = "the manifest names another solver";
    return out;
  }
  out.goals = m->goals.size();
  for (const auto &[key, e] : m->goals) {
    std::optional<Verdict> v =
        trustedVerdict(proofsDir, e.goal, solverSignature, keys);
    if (!v || !v->proved || (v->fallback && !e.fallbackAxioms))
      out.unproved.push_back(key);
    else
      out.methods[e.goal] = v->method;
  }
  return out;
}

} // namespace pia::verify::solve
