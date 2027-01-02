// The Pia roots' public keys (ADR 0111, sections 4 and 10.5): the only keys
// whose word a tool takes for which release keys may sign a release. They
// are compiled in from security/roots/*.pub, and no flag, file or variable
// adds one. Each secret half was made inside a hardware token and stays
// there.
//
// //security/roots links the real roots, and is what every released tool
// links. //security/roots:test links only security/roots/test's throwaway
// root, whose secret is in the repository, and is testonly, so Bazel
// refuses to build it into anything that is not itself a test's.

#ifndef PIA_SECURITY_ROOTS_H
#define PIA_SECURITY_ROOTS_H

#include <vector>

#include "cert/Release.h"

namespace pia::roots {

// Every root compiled in. A file that does not read as a root is left out
// here and fails //security/roots:roots_test.
std::vector<cert::RootKey> trusted();

} // namespace pia::roots

#endif // PIA_SECURITY_ROOTS_H
