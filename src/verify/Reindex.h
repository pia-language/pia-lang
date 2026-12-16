#ifndef PIA_VERIFY_REINDEX_H
#define PIA_VERIFY_REINDEX_H

// Quantifiers over an offset index, restated over the absolute one (#1511).
//
// Z3 picks a quantifier's triggers from its body, and it simplifies ground
// terms before it matches them. A fact `forall q. f (c + q) = ...`, with
// `c` free of `q`, has the trigger `f (c + ?q)`, but a goal that names the
// same cell another way, `f (n0 + j)`, or an assert that spells out the
// instance, `f (c + (j - i))`, reaches E-matching as `f (n0 + j)`, which
// the trigger cannot match. The same fact over `x = c + q`,
// `forall x. f x = ...` with `q` read as `x - c`, has the trigger `f ?x`,
// which matches any application of `f`. Bit-vector addition is a bijection,
// so the two say the same thing in either polarity.

#include "mlir/IR/Operation.h"
#include "llvm/ADT/DenseSet.h"

namespace pia::verify {

// Rewrites, in place, a `smt.forall` or `smt.exists` whose bound
// bit-vector variable `q` reaches every function application only as
// `c + q`, with the same `c` free of `q` in each: each use of `q` becomes
// `q - c`, so that the applications read `c + (q - c)`, which the solver's
// rewriter folds to the bare variable. A variable that an application
// reads any other way (`f q` beside `f (c + q)`, or `f (2 * q)`) is left
// alone, so no instance makes a term a trigger matches again (a matching
// loop). So is one the body reads bare somewhere, or whose offset is a
// constant, or that an application of one of `unfolded` reads: functions
// whose definitions the query unfolds, where a bare trigger would fire at
// every application. Returns whether it rewrote any variable.
bool reindexOffsets(mlir::Operation *quantifier,
                    const llvm::DenseSet<mlir::Value> &unfolded);

} // namespace pia::verify

#endif // PIA_VERIFY_REINDEX_H
