#ifndef PIA_TOOLS_PIA_CERT_FILES_H
#define PIA_TOOLS_PIA_CERT_FILES_H

#include <cstdio>
#include <fcntl.h>
#include <fstream>
#include <iterator>
#include <optional>
#include <string>
#include <unistd.h>

// How pia-cert reads and writes whole files.
namespace pia::certtool {

// Writes `text` to a new file `path` with permission bits `mode`; false if
// the file exists or cannot be written, so a key is never overwritten.
inline bool writeNew(const std::string &path, const std::string &text,
                     int mode) {
  int fd = open(path.c_str(), O_WRONLY | O_CREAT | O_EXCL, mode);
  if (fd < 0)
    return false;
  bool ok =
      write(fd, text.data(), text.size()) == static_cast<ssize_t>(text.size());
  return close(fd) == 0 && ok;
}

// Nothing if `path` cannot be read.
inline std::optional<std::string> readAll(const std::string &path) {
  std::ifstream in(path, std::ios::binary);
  if (!in)
    return std::nullopt;
  std::string bytes((std::istreambuf_iterator<char>(in)),
                    std::istreambuf_iterator<char>());
  return bytes;
}

// Replaces `path` with `bytes` all at once, so a reader never sees half.
inline bool replaceFile(const std::string &path, const std::string &bytes) {
  std::string temp = path + ".pia-cert-tmp";
  {
    std::ofstream out(temp, std::ios::binary | std::ios::trunc);
    if (!out.write(bytes.data(), bytes.size()))
      return false;
  }
  return std::rename(temp.c_str(), path.c_str()) == 0;
}

} // namespace pia::certtool

#endif // PIA_TOOLS_PIA_CERT_FILES_H
