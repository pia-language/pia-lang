#ifndef PIA_SUPPORT_FRAME_H
#define PIA_SUPPORT_FRAME_H

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

// The bytes Pia's signed binary files are made of (ADR 0111, section 10.2;
// ADR 0115, amendment 2): big-endian integers, one-byte flags, and fields
// that follow their length as four bytes. Provenance envelopes, seals,
// verdicts and manifests are all written and read with these, so each has
// one encoding and one set of bounds checks.
namespace pia::frame {

inline void putInt(std::string &out, std::uint64_t n, int bytes) {
  for (int shift = 8 * (bytes - 1); shift >= 0; shift -= 8)
    out.push_back(static_cast<char>((n >> shift) & 0xff));
}
inline void putU32(std::string &out, std::size_t n) { putInt(out, n, 4); }
inline void putU64(std::string &out, std::uint64_t n) { putInt(out, n, 8); }
inline void putFlag(std::string &out, bool b) { out.push_back(b ? 1 : 0); }
inline void putField(std::string &out, std::string_view field) {
  putU32(out, field.size());
  out.append(field);
}

// Reads those parts in order and never past the end. After a part that is
// cut short or has no meaning, `ok` is false and every later read gives
// zero or nothing, so a caller may check it once per group of reads.
struct Reader {
  std::string_view rest;
  bool ok = true;

  std::string_view bytes(std::size_t n) {
    if (!ok || rest.size() < n) {
      ok = false;
      return {};
    }
    std::string_view out = rest.substr(0, n);
    rest.remove_prefix(n);
    return out;
  }
  std::uint64_t integer(int size) {
    std::uint64_t n = 0;
    for (char c : bytes(static_cast<std::size_t>(size)))
      n = (n << 8) | static_cast<unsigned char>(c);
    return n;
  }
  std::uint32_t u32() { return static_cast<std::uint32_t>(integer(4)); }
  std::uint64_t u64() { return integer(8); }
  // A byte below `limit`: a flag, or one of a few choices.
  unsigned choice(unsigned limit) {
    auto n = static_cast<unsigned>(integer(1));
    if (n >= limit) {
      ok = false;
      return 0;
    }
    return n;
  }
  bool flag() { return choice(2) == 1; }
  std::string_view field() { return bytes(u32()); }
  // Whether the next bytes are `magic`, which are then behind the reader.
  bool magic(std::string_view expected) {
    ok = bytes(expected.size()) == expected && ok;
    return ok;
  }
  // Whether every byte was read and every part made sense.
  bool done() const { return ok && rest.empty(); }
};

} // namespace pia::frame

#endif // PIA_SUPPORT_FRAME_H
