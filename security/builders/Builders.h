// The builders' public keys (ADR 0115, decision 8): the only keys whose
// signed verdicts, manifests and receipts piac accepts. They are compiled
// in from security/builders/*.pub; no flag or file adds one, so a key that
// is not here cannot make piac skip a proof. The secret keys are held only
// by the builders (same-repository CI, Dean 2026-12-11), never by piac.
//
// //security/builders links the real keys into piac.
// //security/builders:test links only security/builders/test's key, whose
// secret is in the repository, into the test-only piac that tests use.

#ifndef PIA_SECURITY_BUILDERS_H
#define PIA_SECURITY_BUILDERS_H

#include <vector>

#include "sign/Sign.h"

namespace pia::builders {

// Every key compiled in; a file that does not read as a key is a build
// error in the tests, and is left out here.
std::vector<sign::PublicKey> trusted();

} // namespace pia::builders

#endif // PIA_SECURITY_BUILDERS_H
