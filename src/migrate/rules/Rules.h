// The migration rules, one function per rule (src/migrate/Migrate.h). A
// change that breaks source adds its rule here and to `rules()` in
// Migrate.cpp, with a test in tests/migrate.

#ifndef PIA_MIGRATE_RULES_RULES_H
#define PIA_MIGRATE_RULES_RULES_H

#include "migrate/Migrate.h"

namespace pia::migrate {

// ADR 0064: `let n = type e` made an alias of `e` and now makes a new type.
Rule typeMakesDistinct();

// ADR 0046, a box's state: every contract states the state of each box over
// a concept in its signature.
Rule boxStates();

// ADR 0103: a write to a lender ends its loans unless the parameter is
// `@keeps`.
Rule keepsLoans();

// ADR 0103, section 4: a map's `insert m k v` gives k's spot, not a bool.
Rule insertGivesSpot();

// ADR 0112: a record pattern names every field, or ends with `; _`.
Rule recordPatternRest();

// ADR 0100, amended: Pia.Mem.SparseHash's calls take no slab; the map
// takes its allocators once, at construction.
Rule sparseTakesNoSlab();

// ADR 0114, amended: Pia.Mem.HashMap's keys and values meet
// Pia.Mem.Release.Release, so its importers import Pia.Mem.Release.
Rule hashMapTakesRelease();

// ADR 0100, steps 3 and 7: Pia.Mem.Vec's vector holds a Freeing
// allocator, gives its old buffer back on growth, and is freed.
Rule vecTakesFreeing();

// ADR 0100, step 7 (#1076): Pia.Mem.Map's flat maps and sets hold
// Freeing allocators, give their old buffers back, and are freed.
Rule mapTakesFreeing();

// #1166: a local slice is written, directly or by a call, only when it is
// declared `mutable`.
Rule sliceLocalsMutable();

// ADR 0120, step 9: Pia.Mem.Heap's `make` picks the heap's owner, so it
// takes no id.
Rule heapMakesOwner();

// ADR 0120, step 8: `box t` takes its slot from its type's object cache,
// so `box` takes no region and `make` no allocator.
Rule boxTakesTypeHeap();

Rule hashMapImportsCost();
// ADR 0062 (#711): Pia.Mem.SparseHash states its costs with
// Pia.Math.Cost, so its importers import Pia.Math.Cost.Scan.
Rule sparseMapImportsCost();
// ADR 0062 (#711): Pia.Mem.Nodes states its costs with Pia.Math.Cost, so
// its importers import Pia.Math.Cost.Scan.
Rule nodesImportsCost();
// ADR 0062 (#711): the B+ tree's modules state their costs with
// Pia.Math.Cost, so their importers import Pia.Math.Cost.Scan.
Rule btreeImportsCost();
// ADR 0128, rung A (#1251): Eq, Ord, Hash and Release no longer require
// `weight`; bounds name `cost of same`, `cost of hash` or `cost of
// release`. Retires eq-weight and ord-less-cost.
Rule dropWeight();
// ADR 0102, section 2 (#751): an axiom whose `requires` never holds is an
// error.
Rule axiomNeverApplies();
// ADR 0102, section 3 (#752): a theory with a one-point model is an error
// unless it says `@allow(trivial_model)`.
Rule trivialModel();
// ADR 0102, section 4 (#753): a Lean model that pins no term is an error
// unless it says `@allow(unpinned_model)`.
Rule unpinnedModel();
// #1967: Pia.Mem.Alloc's bump gives up what it lends, and has no `used`.
Rule bumpGivesUp();

// #1741: a type's attributes come after it; one before the '=' was ignored.
Rule typeAttributesAfter();
// #2205: a clause on a theory's abstract function was never checked, and is
// an error.
Rule abstractTakesNoClause();
// #2238: a string has a fixed set of escapes, and any other is an error.
Rule stringEscapes();

} // namespace pia::migrate

#endif // PIA_MIGRATE_RULES_RULES_H
