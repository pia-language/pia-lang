#ifndef PIA_VERIFY_COREFILE_H
#define PIA_VERIFY_COREFILE_H

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

// The core file (ADR 0122, amendment 1): what the contract checker reads of
// a verified module. It holds each function's core operations in the order
// the verifier walks them, the goals each one raised, and how a function
// that raised none was settled. It says nothing of what a goal assumes.
// docs/verifier.md, "The core file", gives the layout.
namespace pia::verify::core {

// How a function is settled. The numbers are the file's.
enum class Settled : std::uint32_t {
  Own = 0,       // by the goals listed at its operations
  Instance = 1,  // by the generic's proof, the function `why` (ADR 0043)
  Lean = 2,      // by a receipt for the Lean theorem that `why` names
  Axiom = 3,     // it is an axiom of the theory that `why` names
  Elsewhere = 4, // for the reason `why` names, the mark on the function
  Dropped = 5,   // it is a shared proof that did not hold, and proves nothing
  Copy = 6,      // a copy at a proof's stand-ins, by the proof `why`
};

struct Goal {
  std::uint32_t kind = 0;   // contract::ObligationKind
  std::uint32_t status = 0; // verify::Status
  std::string claim;
};

struct Op {
  std::string name; // "pia_contract.ensures"
  // The operation it is nested in: 0 for none, or 1 more than its index in
  // the function.
  std::uint32_t parent = 0;
  std::string callee; // the function a call names, or empty
  std::vector<Goal> goals;
};

struct Function {
  std::string name;
  Settled settled = Settled::Own;
  std::string why;
  std::vector<Op> ops;
};

// The file's bytes. One value has one encoding.
std::string write(const std::vector<Function> &functions);

} // namespace pia::verify::core

#endif // PIA_VERIFY_COREFILE_H
