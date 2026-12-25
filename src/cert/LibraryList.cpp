#include "cert/LibraryList.h"

#include "sign/Sign.h"
#include "support/Frame.h"

#include <array>
#include <cstdint>

namespace pia::cert {

namespace {

constexpr std::string_view kMagic{"PIALIB\0\1", 8};
constexpr std::size_t kHashBytes = 32;

bool putHash(std::string &out, std::string_view hex) {
  std::array<std::uint8_t, kHashBytes> hash;
  if (!sign::fromHex(hex, hash.data(), hash.size()))
    return false;
  out.append(hash.begin(), hash.end());
  return true;
}

std::string takeHash(frame::Reader &in) {
  std::string_view bytes = in.bytes(kHashBytes);
  return sign::toHex(reinterpret_cast<const std::uint8_t *>(bytes.data()),
                     bytes.size());
}

} // namespace

std::optional<std::string> writeLibraryList(const LibraryList &list) {
  std::string out(kMagic);
  if (!putHash(out, list.compiler))
    return std::nullopt;
  frame::putU32(out, list.files.size());
  for (const auto &[name, hash] : list.files) {
    frame::putField(out, name);
    if (!putHash(out, hash))
      return std::nullopt;
  }
  return out;
}

std::optional<LibraryList> readLibraryList(std::string_view bytes) {
  frame::Reader in{bytes};
  in.magic(kMagic);
  LibraryList list;
  list.compiler = takeHash(in);
  for (std::uint32_t left = in.u32(); in.ok && left > 0; --left) {
    std::string name(in.field());
    std::string hash = takeHash(in);
    if (!list.files.empty() && name <= list.files.rbegin()->first)
      return std::nullopt;
    list.files.emplace_hint(list.files.end(), std::move(name), std::move(hash));
  }
  if (!in.done())
    return std::nullopt;
  return list;
}

} // namespace pia::cert
