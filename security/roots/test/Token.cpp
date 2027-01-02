// A stand-in for a hardware token in tests (tools/release/token.sh has the
// real one): signs a file's bytes with the throwaway root's Ed25519 key.
//
//   throwaway_token <secret> <message> <signature>
//
// It is the only program here that signs as a root, and it is testonly.

#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>

#include "sign/Sign.h"

extern "C" {
#include "Hacl_Ed25519.h"
}

namespace {
std::string read(const char *path) {
  std::ifstream in(path, std::ios::binary);
  return {std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>()};
}
} // namespace

int main(int argc, char **argv) {
  if (argc != 4) {
    std::cerr << "usage: throwaway_token <secret> <message> <signature>\n";
    return 2;
  }
  std::string secret = read(argv[1]);
  std::string message = read(argv[2]);
  std::uint8_t seed[32];
  std::uint8_t signature[64];
  constexpr std::string_view kHeader = "pia-throwaway-root 1\nseed ";
  if (secret.size() != kHeader.size() + 65 ||
      secret.compare(0, kHeader.size(), kHeader) != 0 ||
      !pia::sign::fromHex(std::string_view(secret).substr(kHeader.size(), 64),
                          seed, 32)) {
    std::cerr << "throwaway_token: " << argv[1] << " is not its key\n";
    return 2;
  }
  Hacl_Ed25519_sign(signature, seed, static_cast<std::uint32_t>(message.size()),
                    reinterpret_cast<std::uint8_t *>(message.data()));
  std::ofstream out(argv[3], std::ios::binary);
  out.write(reinterpret_cast<const char *>(signature), sizeof signature);
  return out.flush() ? 0 : 2;
}
