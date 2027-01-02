#ifndef PIA_TOOLS_PIA_CERT_RELEASE_H
#define PIA_TOOLS_PIA_CERT_RELEASE_H

#include <optional>
#include <string>

#include "cert/Release.h"

// pia-cert's commands for the Pia roots and signed releases (ADR 0111, step
// 3). Each returns pia-cert's exit status.
namespace pia::certtool {

// Prints how `pia-cert root` and `pia-cert release` are called; returns 2.
int releaseUsage();
int root(int argc, char **argv);
int release(int argc, char **argv);

// The signed release in the file at `path`, if the roots compiled in vouch
// for it and it has a piac whose SHA-256 is `compiler`. Nothing, with
// `error` set, otherwise.
std::optional<cert::Release> releaseOf(const std::string &path,
                                       const std::string &compiler,
                                       std::string &error);

} // namespace pia::certtool

#endif // PIA_TOOLS_PIA_CERT_RELEASE_H
