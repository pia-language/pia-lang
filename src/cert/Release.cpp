#include "cert/Release.h"

#include "support/Cat.h"
#include "support/Frame.h"

#include <algorithm>
#include <charconv>
#include <cstdint>

namespace pia::cert {

namespace {

constexpr std::string_view kReleaseMagic{"PIAREL\0\1", 8};

bool isHex(std::string_view s, std::size_t digits) {
  return s.size() == digits && std::all_of(s.begin(), s.end(), [](char c) {
           return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f');
         });
}

// A value that fits on its line: not empty, printable ASCII, and with no
// space at either end.
bool isText(std::string_view s) {
  return !s.empty() && s.front() != ' ' && s.back() != ' ' &&
         std::all_of(s.begin(), s.end(),
                     [](char c) { return c >= ' ' && c <= '~'; });
}
bool isWord(std::string_view s) {
  return isText(s) && s.find(' ') == std::string_view::npos;
}

// A number with no leading zero, as a statement writes one.
bool number(std::string_view s, unsigned &out) {
  if (s.empty() || (s.size() > 1 && s.front() == '0'))
    return false;
  auto [end, error] = std::from_chars(s.data(), s.data() + s.size(), out);
  return error == std::errc() && end == s.data() + s.size();
}

// Reads `tag value` lines in order. A reader checks each value, then that
// encoding the result gives the text back, so each statement has one form.
struct Lines {
  std::string_view rest;
  bool ok = true;

  std::string_view line() {
    std::size_t end = rest.find('\n');
    if (!ok || end == std::string_view::npos) {
      ok = false;
      return {};
    }
    std::string_view out = rest.substr(0, end);
    rest.remove_prefix(end + 1);
    return out;
  }
  bool at(std::string_view tag) const {
    return ok && rest.size() > tag.size() && rest.starts_with(tag) &&
           rest[tag.size()] == ' ';
  }
  std::string_view value(std::string_view tag) {
    ok = at(tag);
    std::string_view l = line();
    return ok ? l.substr(tag.size() + 1) : std::string_view();
  }
};

// Splits `s` at its last space: a name, and the hash or number after it.
bool splitLast(std::string_view s, std::string_view &name,
               std::string_view &last) {
  std::size_t space = s.rfind(' ');
  if (space == std::string_view::npos)
    return false;
  name = s.substr(0, space);
  last = s.substr(space + 1);
  return true;
}

} // namespace

std::string RootKey::id() const {
  std::string hashed(sign::kRootAlgorithm);
  hashed.append(bytes.begin(), bytes.end());
  return sign::sha256Hex(hashed);
}

std::string encode(const RootKey &key) {
  return cat("pia-root-key 1\nalgorithm ", std::string(sign::kRootAlgorithm),
             "\nkey ", sign::toHex(key.bytes.data(), key.bytes.size()), "\nid ",
             key.id(), "\nname ", key.name, "\n");
}

std::optional<RootKey> decodeRootKey(std::string_view text) {
  Lines in{text};
  RootKey key;
  if (in.line() != "pia-root-key 1" ||
      in.value("algorithm") != sign::kRootAlgorithm ||
      !sign::fromHex(in.value("key"), key.bytes.data(), key.bytes.size()))
    return std::nullopt;
  in.value("id");
  key.name = std::string(in.value("name"));
  if (!in.ok || !isText(key.name) || encode(key) != text)
    return std::nullopt;
  return key;
}

std::optional<sign::RootKeyBytes> rootKeyFromPem(std::string_view pem) {
  constexpr std::string_view kBegin = "-----BEGIN PUBLIC KEY-----";
  constexpr std::string_view kEnd = "-----END PUBLIC KEY-----";
  // RFC 8410: SEQUENCE { SEQUENCE { OID 1.3.101.112 }, BIT STRING of the key }
  constexpr std::string_view kPrefix{
      "\x30\x2a\x30\x05\x06\x03\x2b\x65\x70\x03\x21\x00", 12};
  std::size_t begin = pem.find(kBegin);
  std::size_t end = pem.find(kEnd);
  if (begin == std::string_view::npos || end == std::string_view::npos ||
      end < begin + kBegin.size())
    return std::nullopt;
  std::string der;
  std::uint32_t bits = 0;
  int have = 0;
  for (char c :
       pem.substr(begin + kBegin.size(), end - begin - kBegin.size())) {
    constexpr std::string_view kDigits =
        "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    if (c == '\n' || c == '\r' || c == '=')
      continue;
    std::size_t digit = kDigits.find(c);
    if (digit == std::string_view::npos)
      return std::nullopt;
    bits = (bits << 6) | static_cast<std::uint32_t>(digit);
    have += 6;
    if (have >= 8) {
      have -= 8;
      der.push_back(static_cast<char>((bits >> have) & 0xff));
    }
  }
  sign::RootKeyBytes key;
  if (der.size() != kPrefix.size() + key.size() || !der.starts_with(kPrefix))
    return std::nullopt;
  std::copy(der.begin() + kPrefix.size(), der.end(), key.begin());
  return key;
}

bool isSeries(std::string_view series) {
  std::size_t dot = series.find('.');
  unsigned n = 0;
  return dot != std::string_view::npos && number(series.substr(0, dot), n) &&
         number(series.substr(dot + 1), n);
}

bool inSeries(std::string_view version, std::string_view series) {
  unsigned patch = 0;
  return isSeries(series) && version.size() > series.size() + 1 &&
         version.starts_with(series) && version[series.size()] == '.' &&
         number(version.substr(series.size() + 1), patch);
}

std::string certificateStatement(std::string_view series,
                                 const sign::PublicKey &key) {
  return cat("pia-release-key 1\nseries ", std::string(series), "\nkey ",
             key.id(), "\n");
}

std::string encode(const KeyCertificate &c) {
  return cat(certificateStatement(c.series, c.key), "public ",
             sign::toHex(c.key.bytes.data(), c.key.bytes.size()), "\nroot ",
             c.root, "\nsignature ",
             sign::toHex(c.signature.data(), c.signature.size()), "\n");
}

std::optional<KeyCertificate> decodeCertificate(std::string_view text,
                                                std::string &error) {
  Lines in{text};
  KeyCertificate c;
  bool ok = in.line() == "pia-release-key 1";
  c.series = std::string(in.value("series"));
  in.value("key");
  ok &=
      sign::fromHex(in.value("public"), c.key.bytes.data(), c.key.bytes.size());
  c.root = std::string(in.value("root"));
  ok &= sign::fromHex(in.value("signature"), c.signature.data(),
                      c.signature.size());
  // Encoding writes the id the key has, so a `key` line that names another
  // one does not survive this.
  if (!ok || !in.ok || !isSeries(c.series) || !isHex(c.root, 64) ||
      encode(c) != text) {
    error = "not a release key's certificate";
    return std::nullopt;
  }
  return c;
}

std::string checkCertificate(const KeyCertificate &c,
                             const std::vector<RootKey> &roots) {
  auto root = std::find_if(roots.begin(), roots.end(),
                           [&](const RootKey &r) { return r.id() == c.root; });
  if (root == roots.end())
    return cat("its release key is certified by root ", c.root,
               ", which this tool does not trust");
  if (!sign::verifyRoot(root->bytes, kCertificateKind,
                        certificateStatement(c.series, c.key), c.signature))
    return cat("root ", c.root, " did not sign its release key's certificate");
  return "";
}

std::string encode(const ReleaseStatement &s) {
  std::string out =
      cat("pia-release 1\nversion ", s.version, "\ncommit ", s.commit,
          "\nsource ", s.source, "\nlock ", s.lock, "\ntoolchain ", s.toolchain,
          " ", s.toolchainHash, "\ntarget ", s.target, "\n");
  for (const auto &[name, hash] : s.files)
    out += cat("file ", name, " ", hash, "\n");
  return out += cat("solver ", s.solver, "\nabi ", s.abi, "\nreproduced ",
                    s.reproduced, "\n");
}

std::optional<ReleaseStatement> decodeRelease(std::string_view text,
                                              std::string &error) {
  Lines in{text};
  ReleaseStatement s;
  bool ok = in.line() == "pia-release 1";
  s.version = std::string(in.value("version"));
  s.commit = std::string(in.value("commit"));
  s.source = std::string(in.value("source"));
  s.lock = std::string(in.value("lock"));
  std::string_view name, hash;
  ok &= splitLast(in.value("toolchain"), name, hash) && isText(name) &&
        isHex(hash, 64);
  s.toolchain = std::string(name);
  s.toolchainHash = std::string(hash);
  s.target = std::string(in.value("target"));
  while (ok && in.at("file")) {
    ok = splitLast(in.value("file"), name, hash) && isWord(name) &&
         isHex(hash, 64);
    s.files.emplace(name, hash);
  }
  s.solver = std::string(in.value("solver"));
  ok &= number(in.value("abi"), s.abi);
  ok &= number(in.value("reproduced"), s.reproduced);
  std::size_t dot = s.version.rfind('.');
  if (!ok || !in.ok || dot == std::string::npos ||
      !inSeries(s.version, std::string_view(s.version).substr(0, dot)) ||
      !isHex(s.commit, 40) || !isHex(s.source, 64) || !isHex(s.lock, 64) ||
      !isWord(s.target) || !isText(s.solver) || s.files.empty() ||
      encode(s) != text) {
    error = "not a release statement in its one form";
    return std::nullopt;
  }
  return s;
}

std::string encode(const SignedRelease &r) {
  std::string out(kReleaseMagic);
  frame::putField(out, r.statement);
  frame::putField(out, encode(r.certificate));
  frame::putField(out, {reinterpret_cast<const char *>(r.signature.data()),
                        r.signature.size()});
  return out;
}

std::optional<SignedRelease> decodeSignedRelease(std::string_view bytes,
                                                 std::string &error) {
  frame::Reader in{bytes};
  in.magic(kReleaseMagic);
  SignedRelease r;
  r.statement = std::string(in.field());
  std::string_view certificate = in.field();
  std::string_view signature = in.field();
  if (!in.done() || signature.size() != r.signature.size()) {
    error = "not a signed release";
    return std::nullopt;
  }
  std::copy(signature.begin(), signature.end(), r.signature.begin());
  std::optional<KeyCertificate> c = decodeCertificate(certificate, error);
  if (!c)
    return std::nullopt;
  r.certificate = std::move(*c);
  return r;
}

std::optional<Release> checkRelease(std::string_view bytes,
                                    const std::vector<RootKey> &roots,
                                    std::string &error) {
  std::optional<SignedRelease> r = decodeSignedRelease(bytes, error);
  if (!r)
    return std::nullopt;
  // The signatures come first, so the statement is read only once it is
  // known to be what a trusted key signed.
  error = checkCertificate(r->certificate, roots);
  if (!error.empty())
    return std::nullopt;
  std::string key = r->certificate.key.id();
  if (!sign::verify(r->certificate.key, kReleaseKind, r->statement,
                    r->signature)) {
    error = cat("release key ", key, " did not sign it");
    return std::nullopt;
  }
  std::optional<ReleaseStatement> s = decodeRelease(r->statement, error);
  if (!s)
    return std::nullopt;
  if (!inSeries(s->version, r->certificate.series)) {
    error = cat("its key may sign ", r->certificate.series,
                " releases, not version ", s->version);
    return std::nullopt;
  }
  return Release{std::move(*s), sign::sha256Hex(r->statement),
                 r->certificate.root, std::move(key)};
}

} // namespace pia::cert
