// Signed module statements and envelopes (Provenance.h, ADR 0111 step 2).

#include "cert/Provenance.h"

#include <algorithm>
#include <cstdint>
#include <memory>

#include "llvm/ADT/StringRef.h"
#include "llvm/BinaryFormat/ELF.h"
#include "llvm/ObjCopy/ConfigManager.h"
#include "llvm/ObjCopy/ObjCopy.h"
#include "llvm/Object/ELFObjectFile.h"
#include "llvm/Object/MachO.h"
#include "llvm/Object/ObjectFile.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::cert {
namespace {

constexpr std::string_view kStatementHeader = "pia-module 1";
constexpr std::string_view kEnvelopeMagic{"PIAENV\0\1", 8};
constexpr std::string_view kRoles[] = {"producer", "builder", "rebuilder",
                                       "release"};

bool isHex64(std::string_view s) {
  return s.size() == 64 && std::all_of(s.begin(), s.end(), [](char c) {
           return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f');
         });
}

// The name an object file gives a section, with its segment on Mach-O, so
// `__TEXT,__text` and `__DATA,__text` are told apart.
std::string sectionName(const llvm::object::ObjectFile &file,
                        const llvm::object::SectionRef &s) {
  llvm::Expected<llvm::StringRef> name = s.getName();
  if (!name) {
    llvm::consumeError(name.takeError());
    return {};
  }
  if (const auto *macho = llvm::dyn_cast<llvm::object::MachOObjectFile>(&file))
    return (macho->getSectionFinalSegmentName(s.getRawDataRefImpl()) + "," +
            *name)
        .str();
  return name->str();
}

bool isSignatureSection(std::string_view name) {
  return name == ".pia_sig" || name == "__PIA_SIG,__sig";
}

bool isCertificateSection(std::string_view name) {
  return name == ".pia_cert" || name == "__TEXT,__pia_cert";
}

// Sections whose bytes a rewrite renumbers: they are hashed through what
// they describe (symbols, relocations), never by their bytes.
bool isTable(const llvm::object::ObjectFile &file,
             const llvm::object::SectionRef &s) {
  if (!file.isELF())
    return false;
  switch (llvm::object::ELFSectionRef(s).getType()) {
  case llvm::ELF::SHT_NULL:
  case llvm::ELF::SHT_SYMTAB:
  case llvm::ELF::SHT_STRTAB:
  case llvm::ELF::SHT_REL:
  case llvm::ELF::SHT_RELA:
  case llvm::ELF::SHT_SYMTAB_SHNDX:
  case llvm::ELF::SHT_LLVM_ADDRSIG:
    return true;
  default:
    return false;
  }
}

// A symbol's name, or for a section symbol, which has none, its section's.
std::string symbolName(const llvm::object::ObjectFile &file,
                       const llvm::object::SymbolRef &sym) {
  llvm::Expected<llvm::StringRef> name = sym.getName();
  if (name && !name->empty())
    return name->str();
  if (!name)
    llvm::consumeError(name.takeError());
  llvm::Expected<llvm::object::section_iterator> sec = sym.getSection();
  if (!sec) {
    llvm::consumeError(sec.takeError());
    return "?";
  }
  if (*sec == file.section_end())
    return "?";
  return "#" + sectionName(file, **sec);
}

void putU32(std::string &out, std::size_t n) {
  for (int shift = 24; shift >= 0; shift -= 8)
    out.push_back(static_cast<char>((n >> shift) & 0xff));
}

void putField(std::string &out, std::string_view field) {
  putU32(out, field.size());
  out.append(field);
}

// Reads the envelope's fields in order, refusing to run past its end.
struct Reader {
  std::string_view rest;
  bool ok = true;

  std::uint32_t u32() {
    if (rest.size() < 4) {
      ok = false;
      return 0;
    }
    std::uint32_t n = 0;
    for (int i = 0; i < 4; ++i)
      n = (n << 8) | static_cast<unsigned char>(rest[i]);
    rest.remove_prefix(4);
    return n;
  }
  std::string_view bytes(std::size_t n) {
    if (!ok || rest.size() < n) {
      ok = false;
      return {};
    }
    std::string_view out = rest.substr(0, n);
    rest.remove_prefix(n);
    return out;
  }
  std::string_view field() { return bytes(u32()); }
};

} // namespace

std::string encode(const Statement &s) {
  std::string out;
  llvm::raw_string_ostream os(out);
  os << kStatementHeader << "\nmodule " << s.module << "\ncertificate "
     << s.certificate << "\n";
  for (const Interface &i : s.ifaces)
    os << "iface " << i.name << " " << i.hash << "\n";
  os << "object " << s.target << " " << s.object << "\ncompiler piac "
     << s.compilerVersion << " " << s.compiler << "\nrelease " << s.release
     << "\nsource " << s.source << "\n";
  for (const Import &i : s.imports)
    os << "import " << i.module << " " << i.statement << "\n";
  os << "builder " << s.builder << "\n";
  return out;
}

std::optional<Statement> decodeStatement(std::string_view text,
                                         std::string &error) {
  Statement s;
  llvm::SmallVector<llvm::StringRef, 16> lines;
  llvm::StringRef(text).split(lines, '\n');
  if (lines.empty() || !lines.back().empty()) {
    error = "the statement does not end in a newline";
    return std::nullopt;
  }
  lines.pop_back();
  if (lines.empty() || lines.front() != llvm::StringRef(kStatementHeader)) {
    error = "not a module statement (no 'pia-module 1' line)";
    return std::nullopt;
  }
  // Lines are read in any order here; encoding the result must give the
  // text back, which refuses an order, repeat or spacing that is not the
  // one canonical form.
  for (llvm::StringRef line : llvm::ArrayRef(lines).drop_front()) {
    auto [tag, rest] = line.split(' ');
    llvm::SmallVector<llvm::StringRef, 4> f;
    rest.split(f, ' ');
    bool ok = true;
    if (tag == "module") {
      ok = f.size() <= 1;
      s.module = rest.str();
    } else if (tag == "certificate") {
      ok = isHex64(rest);
      s.certificate = rest.str();
    } else if (tag == "iface") {
      ok = f.size() == 2 && isHex64(f[1]);
      if (ok)
        s.ifaces.push_back({f[0].str(), f[1].str()});
    } else if (tag == "object") {
      ok = f.size() == 2 && isHex64(f[1]);
      if (ok) {
        s.target = f[0].str();
        s.object = f[1].str();
      }
    } else if (tag == "compiler") {
      ok = f.size() == 3 && f[0] == "piac" && isHex64(f[2]);
      if (ok) {
        s.compilerVersion = f[1].str();
        s.compiler = f[2].str();
      }
    } else if (tag == "release") {
      ok = rest == "-" || isHex64(rest);
      s.release = rest.str();
    } else if (tag == "source") {
      ok = isHex64(rest);
      s.source = rest.str();
    } else if (tag == "import") {
      ok = f.size() == 2 && isHex64(f[1]);
      if (ok)
        s.imports.push_back({f[0].str(), f[1].str()});
    } else if (tag == "builder") {
      ok = !rest.empty();
      s.builder = rest.str();
    } else {
      ok = false;
    }
    if (!ok) {
      error = ("the statement has a malformed line: '" + line + "'").str();
      return std::nullopt;
    }
  }
  if (s.certificate.empty() || s.object.empty() || s.compiler.empty() ||
      s.source.empty() || s.builder.empty()) {
    error = "the statement is missing a line";
    return std::nullopt;
  }
  // Canonical: the text must be exactly what encoding it gives back.
  if (encode(s) != text) {
    error = "the statement is not in canonical form";
    return std::nullopt;
  }
  return s;
}

bool isRole(std::string_view role) {
  return std::find(std::begin(kRoles), std::end(kRoles), role) !=
         std::end(kRoles);
}

std::string kindFor(std::string_view role) {
  std::string kind = "pia-module:";
  kind.append(role);
  return kind;
}

std::string encode(const Envelope &e) {
  std::string out(kEnvelopeMagic);
  putField(out, e.statement);
  putU32(out, e.signatures.size());
  for (const EnvelopeSignature &s : e.signatures) {
    putField(out, s.algorithm);
    putField(out, s.role);
    std::uint8_t id[32];
    sign::fromHex(s.keyId, id, sizeof id);
    out.append(reinterpret_cast<const char *>(id), sizeof id);
    putField(out, std::string_view(
                      reinterpret_cast<const char *>(s.signature.data()),
                      s.signature.size()));
  }
  return out;
}

std::optional<Envelope> decodeEnvelope(std::string_view bytes,
                                       std::string &error) {
  if (bytes.substr(0, kEnvelopeMagic.size()) != kEnvelopeMagic) {
    error = "not a Pia signature envelope";
    return std::nullopt;
  }
  Reader r{bytes.substr(kEnvelopeMagic.size())};
  Envelope e;
  e.statement = std::string(r.field());
  std::uint32_t count = r.u32();
  for (std::uint32_t i = 0; r.ok && i < count; ++i) {
    EnvelopeSignature s;
    s.algorithm = std::string(r.field());
    s.role = std::string(r.field());
    std::string_view id = r.bytes(32);
    std::string_view sig = r.field();
    if (!r.ok)
      break;
    if (s.algorithm != sign::kAlgorithm) {
      error = "the envelope has a signature by an unknown algorithm '" +
              s.algorithm + "'";
      return std::nullopt;
    }
    if (!isRole(s.role)) {
      error =
          "the envelope has a signature in an unknown role '" + s.role + "'";
      return std::nullopt;
    }
    if (sig.size() != s.signature.size()) {
      error = "the envelope has a signature of the wrong size";
      return std::nullopt;
    }
    s.keyId = sign::toHex(reinterpret_cast<const std::uint8_t *>(id.data()),
                          id.size());
    std::copy(sig.begin(), sig.end(), s.signature.begin());
    for (const EnvelopeSignature &other : e.signatures)
      if (other.keyId == s.keyId && other.role == s.role) {
        error = "the envelope has two signatures by one key in one role";
        return std::nullopt;
      }
    e.signatures.push_back(std::move(s));
  }
  if (!r.ok || !r.rest.empty()) {
    error = r.ok ? "the envelope has bytes after its last signature"
                 : "the envelope is cut short";
    return std::nullopt;
  }
  return e;
}

ObjectFacts readObjectFacts(std::string_view bytes) {
  ObjectFacts facts;
  std::unique_ptr<llvm::MemoryBuffer> buffer =
      llvm::MemoryBuffer::getMemBuffer(llvm::StringRef(bytes), "object",
                                       /*RequiresNullTerminator=*/false);
  llvm::Expected<std::unique_ptr<llvm::object::ObjectFile>> parsed =
      llvm::object::ObjectFile::createObjectFile(buffer->getMemBufferRef());
  if (!parsed) {
    facts.error = llvm::toString(parsed.takeError());
    return facts;
  }
  const llvm::object::ObjectFile &file = **parsed;
  std::string text;
  llvm::raw_string_ostream os(text);
  os << "pia-object 1\nformat " << file.getFileFormatName() << "\n";
  for (const llvm::object::SectionRef &s : file.sections()) {
    std::string name = sectionName(file, s);
    llvm::Expected<llvm::StringRef> contents =
        s.isBSS() ? llvm::Expected<llvm::StringRef>(llvm::StringRef())
                  : s.getContents();
    if (!contents) {
      facts.error = llvm::toString(contents.takeError());
      return facts;
    }
    if (isSignatureSection(name)) {
      std::string error;
      facts.envelope = decodeEnvelope(*contents, error);
      if (!facts.envelope) {
        facts.error = "its signature section: " + error;
        return facts;
      }
      continue;
    }
    if (isCertificateSection(name))
      facts.certificate = sign::sha256Hex(*contents);
    if (isTable(file, s))
      continue;
    os << "section " << name << " " << s.getSize() << " "
       << s.getAlignment().value() << " "
       << (s.isBSS() ? std::string("bss") : sign::sha256Hex(*contents)) << "\n";
    for (const llvm::object::RelocationRef &r : s.relocations()) {
      llvm::SmallString<32> type;
      r.getTypeName(type);
      os << "reloc " << r.getOffset() << " " << type << " ";
      llvm::object::symbol_iterator sym = r.getSymbol();
      os << (sym == file.symbol_end() ? std::string("-")
                                      : symbolName(file, *sym));
      if (file.isELF()) {
        llvm::Expected<int64_t> addend =
            llvm::object::ELFRelocationRef(r).getAddend();
        if (addend)
          os << " " << *addend;
        else
          llvm::consumeError(addend.takeError());
      }
      os << "\n";
    }
  }
  // Symbols sorted, so a rewrite that orders them differently does not
  // change the hash; what each one is stays in its line.
  std::vector<std::string> symbols;
  for (const llvm::object::SymbolRef &sym : file.symbols()) {
    std::string line;
    llvm::raw_string_ostream ls(line);
    ls << "symbol " << symbolName(file, sym) << " ";
    llvm::Expected<llvm::object::section_iterator> sec = sym.getSection();
    if (!sec)
      llvm::consumeError(sec.takeError());
    if (sec && *sec != file.section_end())
      ls << sectionName(file, **sec);
    else
      ls << "-";
    llvm::Expected<std::uint64_t> value = sym.getValue();
    if (value)
      ls << " " << *value;
    else
      llvm::consumeError(value.takeError());
    llvm::Expected<std::uint32_t> flags = sym.getFlags();
    if (flags)
      ls << " " << *flags;
    else
      llvm::consumeError(flags.takeError());
    // ELF symbols' sizes and types, which the generic flags leave out.
    if (file.isELF()) {
      llvm::object::ELFSymbolRef e(sym);
      ls << " " << e.getSize() << " " << unsigned(e.getELFType());
    }
    symbols.push_back(std::move(line));
  }
  std::sort(symbols.begin(), symbols.end());
  for (const std::string &line : symbols)
    os << line << "\n";
  facts.hash = sign::sha256Hex(text);
  return facts;
}

std::string sourceHash(
    const std::vector<std::pair<std::string, std::string>> &namesAndBytes) {
  std::vector<std::string> lines;
  lines.reserve(namesAndBytes.size());
  for (const auto &[name, bytes] : namesAndBytes)
    lines.push_back(sign::sha256Hex(bytes) + " " + name + "\n");
  std::sort(lines.begin(), lines.end(),
            [](const std::string &a, const std::string &b) {
              return a.substr(65) < b.substr(65);
            });
  std::string text;
  for (const std::string &line : lines)
    text += line;
  return sign::sha256Hex(text);
}

std::optional<std::string> withEnvelope(std::string_view object,
                                        const Envelope &envelope,
                                        std::string &error) {
  std::unique_ptr<llvm::MemoryBuffer> buffer =
      llvm::MemoryBuffer::getMemBuffer(llvm::StringRef(object), "object",
                                       /*RequiresNullTerminator=*/false);
  llvm::Expected<std::unique_ptr<llvm::object::ObjectFile>> parsed =
      llvm::object::ObjectFile::createObjectFile(buffer->getMemBufferRef());
  if (!parsed) {
    error = llvm::toString(parsed.takeError());
    return std::nullopt;
  }
  bool macho = (*parsed)->isMachO();
  if (!macho && !(*parsed)->isELF()) {
    error = "only ELF and Mach-O objects can hold a signature section";
    return std::nullopt;
  }
  std::string name = macho ? "__PIA_SIG,__sig" : ".pia_sig";
  bool has = false;
  for (const llvm::object::SectionRef &s : (*parsed)->sections())
    has = has || isSignatureSection(sectionName(**parsed, s));
  // An existing section is removed first and the new one added in a second
  // pass: Mach-O cannot grow a section in place, and a signature added to
  // an envelope always grows it.
  std::string current(object);
  if (has) {
    llvm::objcopy::ConfigManager config;
    llvm::Expected<llvm::objcopy::NameOrPattern> pattern =
        llvm::objcopy::NameOrPattern::create(name,
                                             llvm::objcopy::MatchStyle::Literal,
                                             [](llvm::Error e) { return e; });
    if (!pattern) {
      error = llvm::toString(pattern.takeError());
      return std::nullopt;
    }
    if (llvm::Error e =
            config.Common.ToRemove.addMatcher(std::move(*pattern))) {
      error = llvm::toString(std::move(e));
      return std::nullopt;
    }
    std::string out;
    llvm::raw_string_ostream os(out);
    if (llvm::Error e =
            llvm::objcopy::executeObjcopyOnBinary(config, **parsed, os)) {
      error = llvm::toString(std::move(e));
      return std::nullopt;
    }
    current = std::move(out);
    buffer = llvm::MemoryBuffer::getMemBuffer(llvm::StringRef(current),
                                              "object", false);
    parsed =
        llvm::object::ObjectFile::createObjectFile(buffer->getMemBufferRef());
    if (!parsed) {
      error = llvm::toString(parsed.takeError());
      return std::nullopt;
    }
  }
  llvm::objcopy::ConfigManager config;
  config.Common.AddSection.emplace_back(
      name,
      llvm::MemoryBuffer::getMemBufferCopy(encode(envelope), "signatures"));
  std::string out;
  llvm::raw_string_ostream os(out);
  if (llvm::Error e =
          llvm::objcopy::executeObjcopyOnBinary(config, **parsed, os)) {
    error = llvm::toString(std::move(e));
    return std::nullopt;
  }
  return out;
}

std::optional<Statement> statementFor(std::string_view object,
                                      const BuildFacts &build,
                                      std::string &error) {
  ObjectFacts facts = readObjectFacts(object);
  if (!facts.error.empty()) {
    error = facts.error;
    return std::nullopt;
  }
  if (facts.certificate.empty()) {
    error = "the object has no proof certificate";
    return std::nullopt;
  }
  // The certificate itself, for the module, interfaces and compiler.
  std::unique_ptr<llvm::MemoryBuffer> buffer =
      llvm::MemoryBuffer::getMemBuffer(llvm::StringRef(object), "object",
                                       /*RequiresNullTerminator=*/false);
  llvm::Expected<std::unique_ptr<llvm::object::ObjectFile>> parsed =
      llvm::object::ObjectFile::createObjectFile(buffer->getMemBufferRef());
  if (!parsed) {
    error = llvm::toString(parsed.takeError());
    return std::nullopt;
  }
  std::optional<Certificate> cert;
  for (const llvm::object::SectionRef &s : (*parsed)->sections()) {
    if (!isCertificateSection(sectionName(**parsed, s)))
      continue;
    llvm::Expected<llvm::StringRef> contents = s.getContents();
    if (!contents) {
      error = llvm::toString(contents.takeError());
      return std::nullopt;
    }
    cert = decode(*contents, error);
    if (!cert)
      return std::nullopt;
  }
  if (!cert->manifest.empty() && !cert->manifestChecked) {
    error = "the object was compiled before its goals were proved, and no "
            "proof of them was checked: run piac --check-proofs on it first";
    return std::nullopt;
  }
  // Every interface the module was proved against must be provided, with
  // the hash it was proved against, by a module whose statement is given,
  // so the chain of statements has no gap.
  std::vector<Import> imports;
  for (const std::string &text : build.imports) {
    std::optional<Statement> imported = decodeStatement(text, error);
    if (!imported) {
      error.insert(0, "an imported module's statement: ");
      return std::nullopt;
    }
    imports.push_back({imported->module, sign::sha256Hex(text)});
  }
  for (const Interface &needed : cert->requires_) {
    bool found = false;
    for (const std::string &text : build.imports) {
      std::string ignored;
      std::optional<Statement> imported = decodeStatement(text, ignored);
      for (const Interface &i : imported->ifaces)
        found = found || (i.name == needed.name && i.hash == needed.hash);
    }
    if (!found) {
      error = "the module was proved against '" + needed.name +
              "', but no statement given provides it with that hash";
      return std::nullopt;
    }
  }
  Statement s;
  s.module = cert->module;
  s.certificate = facts.certificate;
  s.ifaces = cert->provides;
  s.target = cert->target;
  s.object = facts.hash;
  s.compilerVersion = cert->prover.empty() ? "dev" : cert->prover;
  s.compiler = sign::sha256Hex(build.compilerBytes);
  s.source = sourceHash(build.sources);
  s.imports = std::move(imports);
  std::sort(
      s.imports.begin(), s.imports.end(),
      [](const Import &a, const Import &b) { return a.module < b.module; });
  s.builder = build.builder;
  return s;
}

std::string checkObject(const Statement &statement, std::string_view object) {
  ObjectFacts facts = readObjectFacts(object);
  if (!facts.error.empty())
    return facts.error;
  if (facts.certificate != statement.certificate)
    return "its certificate is not the one the statement names";
  if (facts.hash != statement.object)
    return "its code or data is not what the statement names";
  return {};
}

std::string checkInterface(const Statement &statement, std::string_view text) {
  std::string hash = interfaceHash(text);
  for (const Interface &i : statement.ifaces)
    if (i.hash == hash)
      return {};
  return "the interface is not one the statement names";
}

bool addSignature(Envelope &envelope, const sign::SecretKey &key,
                  std::string_view role, std::string &error) {
  if (!isRole(role)) {
    error = "unknown role '" + std::string(role) +
            "' (producer, builder, rebuilder or release)";
    return false;
  }
  std::string id = key.publicKey().id();
  for (const EnvelopeSignature &s : envelope.signatures)
    if (s.keyId == id && s.role == role) {
      error = "key " + id + " already signed this statement as " +
              std::string(role);
      return false;
    }
  std::optional<sign::Signature> sig =
      key.sign(kindFor(role), envelope.statement);
  if (!sig) {
    error = "signing failed";
    return false;
  }
  EnvelopeSignature s;
  s.role = std::string(role);
  s.keyId = id;
  s.signature = *sig;
  envelope.signatures.push_back(std::move(s));
  return true;
}

bool verifySignature(const Envelope &envelope, const EnvelopeSignature &s,
                     const sign::PublicKey &key) {
  return s.algorithm == sign::kAlgorithm && key.id() == s.keyId &&
         sign::verify(key, kindFor(s.role), envelope.statement, s.signature);
}

} // namespace pia::cert
