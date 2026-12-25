// What `piac --test` can say later of code whose proofs rest on a foreign
// implementation (ADR 0102, sections 6 and 8): the walks of `G.walk` that
// held, with the functions each one called, and the theory's laws that held
// over a foreign model. `--evidence=FILE` writes it after a run with no
// failure, and reads it back in a build, whose trust report and certificate
// then name the tests beside each function they exercised. It is text, one
// fact to a line, so a repository can keep it beside the case files:
//
//   pia-evidence 1
//   source <SHA-256 of the test file>
//   tested-by piac 0.3.0 x86_64-unknown-linux-gnu
//   linked stack.c <SHA-256>
//   walk Stack.push c_push 100 120098574296745962
//   law Stack.push_size 12
//
// Evidence is never a proof: what it names stays a trusted item.

#ifndef PIA_TOOLS_PIAC_EVIDENCE_H
#define PIA_TOOLS_PIAC_EVIDENCE_H

#include <optional>
#include <string>
#include <vector>

#include "TestMode.h"
#include "cert/Certificate.h"

namespace pia::testmode {

// The run, as the certificate says it, and the test file it was of.
struct Evidence : cert::Tested {
  std::string source; // the SHA-256 of its text
};

// The evidence of a finished run: only what held, and of a walk only the
// functions it called.
Evidence gather(const std::vector<RunCase> &cases);

std::string writeEvidence(const Evidence &e);
// None with `error` set when the text is not evidence.
std::optional<Evidence> readEvidence(const std::string &text,
                                     std::string &error);

} // namespace pia::testmode

#endif // PIA_TOOLS_PIAC_EVIDENCE_H
