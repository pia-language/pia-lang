#include "security/builders/Builders.h"

namespace pia::builders {

namespace {
// The key files, each as a string, from the genrule in BUILD.bazel:
// Keys.inc for piac, TestKeys.inc for the test-only piac.
constexpr const char *kKeyFiles[] = {
#include PIA_BUILDER_KEYS
    nullptr,
};
} // namespace

std::vector<sign::PublicKey> trusted() {
  std::vector<sign::PublicKey> keys;
  for (const char *const *file = kKeyFiles; *file; ++file)
    if (std::optional<sign::PublicKey> key = sign::readPublicKey(*file))
      keys.push_back(*key);
  return keys;
}

} // namespace pia::builders
