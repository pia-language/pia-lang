// The list of what a toolchain's library folder holds (ADR 0138, decision
// 7): the SHA-256 of every file in it and of the piac it was made for,
// sealed as a `pia-library` by a builder's key. A module's bitcode there may
// be linked with no proof beside it, because the builder checked its proofs
// before it signed the list. `pia-cert library` writes it, and coal reads it
// (tools/coal/src/Coal/Evidence.pia).

#ifndef PIA_CERT_LIBRARYLIST_H
#define PIA_CERT_LIBRARYLIST_H

#include <map>
#include <optional>
#include <string>
#include <string_view>

namespace pia::cert {

inline constexpr std::string_view kLibraryKind = "pia-library";
inline constexpr std::string_view kLibraryListName = "library.signed";

struct LibraryList {
  // Hashes are 64 lowercase hex digits. The map keeps the files in the
  // ascending byte order of their names, which is the list's.
  std::string compiler;
  std::map<std::string, std::string> files;

  bool operator==(const LibraryList &other) const {
    return compiler == other.compiler && files == other.files;
  }
};

// "PIALIB" 0 1, the compiler's hash, the number of files as four big-endian
// bytes, then for each its name, after its length as four big-endian bytes,
// and its hash. Null if a hash is not one.
std::optional<std::string> writeLibraryList(const LibraryList &list);
// Null for anything writeLibraryList would not have written.
std::optional<LibraryList> readLibraryList(std::string_view bytes);

} // namespace pia::cert

#endif // PIA_CERT_LIBRARYLIST_H
