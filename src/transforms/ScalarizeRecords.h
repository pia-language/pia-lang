// Replaces every record value with its fields (docs/irgen.md, "Records").
//
// Records are values, so a function that takes a `pixel` takes its four
// fields, one that returns a `pixel` returns four results, and `pia.record`
// and `pia.field` disappear. The verifier and code generation then only see
// scalars, arrays and slices. Each parameter's fields are named after it,
// as in `p.r`, so counterexamples read naturally.

#ifndef PIA_TRANSFORMS_SCALARIZERECORDS_H
#define PIA_TRANSFORMS_SCALARIZERECORDS_H

#include <cstdint>
#include <string>
#include <vector>

#include "dialect/PiaDialect.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/Support/LLVM.h"

namespace pia::transforms {

// Does nothing to a module without records.
mlir::LogicalResult scalarizeRecords(mlir::ModuleOp module);

// The types a value of `t` becomes, in order: a record's fields, depth
// first, a buffer of records as one buffer per field, or `t` itself. A
// recursive value's payload (ADR 0047) is passed as these.
void recordLeaves(mlir::Type t, llvm::SmallVectorImpl<mlir::Type> &out);

// How many of those compiled code keeps: all but spec state.
unsigned codeLeaves(mlir::Type t);

// Whether compiled code has nothing of a record `r`: all its fields are
// spec state. A buffer of them is an address and a length, and code never
// looks at what is there.
bool holdsNoCode(RecordType r);

// Where memory that is viewed as one `r` (`unsafe view at 1`, ADR 0116) holds
// a field that is no record: `path` from it, such as `p.x`, and its bytes. An
// array's elements are there themselves, and a slice's address and length.
struct StoredLeaf {
  std::string path;
  mlir::Type type;
  uint64_t offset = 0, bytes = 0;
};

// The fields of an `r` in memory, in the order it declares them, but for spec
// ones. None if `r` holds something that memory cannot.
std::vector<StoredLeaf> storedLeaves(RecordType r);

}  // namespace pia::transforms

#endif  // PIA_TRANSFORMS_SCALARIZERECORDS_H
