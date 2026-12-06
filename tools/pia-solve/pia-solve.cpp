// pia-solve: decides goals that piac encoded (ADR 0115).
//
// It links the solving library (//src/verify:solve), Z3 and MLIR's
// Presburger library, and none of the front end, so Bazel can cache its
// verdicts by the goal files and this binary alone. Its SHA-256 is the
// solver signature, which piac carries (`piac --solver-signature`) and
// keys its proof cache by.
//
//   pia-solve --signature   the SHA-256 of this binary, measured now
//   pia-solve --version     the solver signature and Z3's version
//
// Deciding goal files comes with `piac --emit=goals` (ADR 0115, step 3).

#include <array>
#include <cstdio>
#include <iostream>
#include <string>
#include <string_view>

#include "z3++.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SHA256.h"

namespace {

// The SHA-256 of this executable's bytes, read from disk: a measurement,
// not a constant, so a changed binary reports its own hash (docs/provenance.md,
// "Self-check at start").
std::string measure(const char *argv0) {
  static int anchor;
  std::string path = llvm::sys::fs::getMainExecutable(argv0, &anchor);
  auto buf = llvm::MemoryBuffer::getFile(path, /*IsText=*/false,
                                         /*RequiresNullTerminator=*/false);
  if (!buf)
    return "";
  llvm::SHA256 h;
  h.update(llvm::arrayRefFromStringRef((*buf)->getBuffer()));
  std::array<uint8_t, 32> digest = h.final();
  return llvm::toHex(digest, /*LowerCase=*/true);
}

int usage() {
  std::cerr << "usage: pia-solve --signature\n"
               "       pia-solve --version\n"
               "Deciding goal files comes with `piac --emit=goals` "
               "(ADR 0115, step 3).\n";
  return 2;
}

} // namespace

int main(int argc, char **argv) {
  if (argc != 2)
    return usage();
  std::string_view arg = argv[1];
  if (arg != "--signature" && arg != "--version")
    return usage();
  std::string signature = measure(argv[0]);
  if (signature.empty()) {
    std::cerr << "pia-solve: cannot read its own executable\n";
    return 1;
  }
  if (arg == "--signature") {
    std::cout << signature << "\n";
    return 0;
  }
  unsigned major, minor, build, revision;
  Z3_get_version(&major, &minor, &build, &revision);
  std::cout << "pia-solve " << signature << "\n"
            << "z3 " << major << "." << minor << "." << build << "\n";
  return 0;
}
