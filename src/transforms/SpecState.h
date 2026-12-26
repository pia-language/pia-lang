#ifndef PIA_TRANSFORMS_SPECSTATE_H
#define PIA_TRANSFORMS_SPECSTATE_H

#include "mlir/IR/BuiltinOps.h"

namespace pia::transforms {

// Spec state (ADR 0058): the storage of each `let spec` local and each
// spec parameter, both marked `pia.spec_state`. IRGen lets code write spec
// state but read it only in contracts, which are gone by now, and in other
// spec writes. So every op that uses spec state, and every op that uses
// one of those, only computes spec state: all of it goes. A call passes
// spec state only for a spec parameter, and those parameters go too, with
// the arguments every call passes for them.
void eraseSpecState(mlir::ModuleOp module);

} // namespace pia::transforms

#endif // PIA_TRANSFORMS_SPECSTATE_H
