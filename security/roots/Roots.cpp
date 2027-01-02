#include "security/roots/Roots.h"

namespace pia::roots {

namespace {
// The key files, each as a string, from the genrule in BUILD.bazel:
// Roots.inc for released tools, TestRoots.inc for the test-only ones.
constexpr const char *kRootFiles[] = {
#include PIA_ROOT_KEYS
    nullptr,
};
} // namespace

std::vector<cert::RootKey> trusted() {
  std::vector<cert::RootKey> roots;
  for (const char *const *file = kRootFiles; *file; ++file)
    if (std::optional<cert::RootKey> root = cert::decodeRootKey(*file))
      roots.push_back(std::move(*root));
  return roots;
}

} // namespace pia::roots
