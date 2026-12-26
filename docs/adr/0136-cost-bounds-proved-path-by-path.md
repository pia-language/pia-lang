# 136. Cost bounds are proved path by path, by lemmas over the bound's own terms

Date: 2026-12-24

Status: Accepted (2026-12-24, Dean, on the design doc's three questions). Tracks [#1592](https://github.com/pia-language/pia-lang/issues/1592) and [#1441](https://github.com/pia-language/pia-lang/issues/1441). Builds on [ADR 0062](0062-cost-bounds-in-contracts.md) (cost bounds) and [ADR 0128](0128-dependent-types-checked-by-z3.md) rung A (`cost of g x`). The design doc with the diagrams and the worked examples is the "Cost theory" doc Dean commented on.

## Context

After #711 put cost bounds on every container, the cost goals became the largest part of the library's proof cost. B+ tree insert went from 176M to 550M, and NodeSparse to 267M. Two kinds of fix had been used and both had run out:

- **Assertions of `spent`.** An `assert (spent calls <= ...)` after each call split one large goal into small ones. It helped where it was first used, then made things worse: in BtreeNodeInsert's `descend`, asserting the bound at the end of each arm took the function from 58M to 240M, and one more after `pick_cap` took it to 2.1G. Removing any of NodeSparse's asserts made that file dearer too.
- **Smaller goals.** Splitting functions moves the cost around; it does not remove it.

Measuring the goals showed two causes.

1. **A bound and the counter it bounds were written as different sums.** IRGen reads each add to a counter as `Pia.Math.Cost.sadd` (#1586), so a path that calls `a`, `b` and `c` has spent `sadd (sadd (sadd 1 a) (sadd 1 b)) (sadd 1 c)`. A bound is written in whatever grouping reads best, such as `sadd (sadd 1 a) (sadd 2 (sadd b c))`. Z3 has to prove the two sums equal under saturation, and it bit-blasts both to do it. With `sadd` transparent, a long bound is a deep `ite` tree.
2. **Any read of `spent` turns that reading off.** IRGen reads counter adds as `sadd` only in a function that never mentions `spent` (`costSadd_`, kept because HashMap's loop proofs had been written for clamped sums and cost 1.03G to 1.71G under `sadd`). One `assert (spent calls <= ...)`, or a lemma given `spent calls` as an argument, makes every add in the function a saturating machine add, and every cost goal in it must then relate those adds to the `sadd` terms of its bound. That is why the asserts stopped paying.

## Decision

1. **A cost bound is proved path by path.** For each path through a function with a cost clause, the function calls a lemma whose `ensures` has on its left the counter that path spends, term for term in call order, with the first charge standing alone, and on its right the bound in its own grouping. Its arguments are the callees' bounds as the calls see them, written at the state each call is made in. The lemma's body is a few `sadd_assoc` and `sadd_mono` steps, or `()` when the solver needs none. The function's own cost goal is then the lemma's fact by congruence: the counter is the lemma's left side, and the bound its right.

   ```ocaml
   (* leaf_add's path that writes: the search a, the hit test b, then a write costing c of at most 15. *)
   let lemma la_path (a : usize) (b : usize) (c : usize) : unit
     requires c <= 15
     ensures sadd (sadd a b) c <= sadd a (sadd b 15)
   = sadd_assoc a b c; sadd_mono b c b 15; sadd_mono a (sadd b c) a (sadd b 15)
   ```

   A lemma per path, not one for all of them: in `descend`, a path that reused the splitting path's lemma cost 68M, and its own lemma (`lvl_skip`) 2.9M.

2. **A function with a cost clause does not read `spent` outside its loop invariants.** A path lemma takes the callees' bounds as arguments, never `spent c`, and the function has no `assert` of `spent`. A function whose loops need `spent` in their invariants keeps the clamped reading, as today. A precondition that the asserts used to carry, such as a callee's `64 * len bs <= sl`, gets its own small assert or lemma about that value.

3. **Exported bounds may name a spec function** (Dean, Q2). A bound may be written as a spec function of the parameters, `costs calls <= descend_calls hh w`, with the definition and the lemmas about it in the module. Callers see one term, and the path lemmas of the function that has the bound are written against its definition. `cost of g x` (ADR 0128) already names a callee's bound inside a clause; this is the same idea for the bound a module exports.

4. **`sadd`'s laws as an opaque theory come later** (Dean, Q1). Making `sadd` opaque, with associativity, commutativity and monotonicity as its axioms, would let the solver regroup sums without bit-blasting them. It waits until the path lemmas and named bounds have been measured across the library, since they may make it unnecessary. What ships without it: bounds that prove, at the costs this ADR's first steps reach. No abstraction is weaker for the wait.

5. **The Pia solver builds this strategy in** (Dean). When the solver is written in Pia, it refines a goal in layers, simplifies each path on its own, and caches the refined facts, so a library does not have to write the path lemmas by hand ([#1676](https://github.com/pia-language/pia-lang/issues/1676), a later release).

## Consequences

- BtreeNodeInsert went from 550M to 466M ([PR 1675](https://github.com/pia-language/pia-lang/pull/1675)): `descend`'s calls bound from 68M to 2.9M, and `leaf_add`'s from 28.5M to 8.1M.
- NodeSparse went from 253M to 187M: `respot` from 17.7M to 8.7M, `spot_for` from 40M to 7M and `room` from 26M to 18M, with every `spent` read gone.
- A path lemma's left side has to match the counter exactly. If it does not, the lemma proves and the goal stays dear. Two things to check: the first charge stands alone (`sadd 1 a`, not `sadd 0 (sadd 1 a)`), and a callee's bound is written at the state of its call, not at entry.
- Path lemmas called by a function that is exported with its definition go in the module's interface, as any helper does; `piac --emit=interface` reports a missing one.
- Z3 still varies from run to run. A lemma that cut one goal can make a postcondition in the same function dearer (NodeSparse's `entry` did, so it keeps its old proof). Measure the whole file, not only the selected function, before keeping a change.
- docs/verifier.md's cost section describes when counters are read as `sadd` and how to prove a bound path by path, and the `pia-contracts` skill teaches the pattern.

## Steps

1. Path lemmas in BtreeNodeInsert (PR 1675) and NodeSparse, with this ADR and the docs.
2. Path lemmas in the other containers whose cost goals are largest: SparseHash, HashMap, NodeHash, BtreePools. Each is its own PR, measured against the proof baseline.
3. Named bounds for the exported bounds that the path lemmas leave large, starting with `descend`.
4. Measure, then decide on `sadd`'s opaque laws. Measured and dropped (see the amendment below).

## Amendment 2026-12-26: `sadd` stays transparent

Dean chose on 2026-12-26 to drop step 4 and route cost goals through the Presburger stage instead.

**What was measured** (2026-12-25, piac at 60974db). Cost goals were 46% of NodeHash (58M of 125M), 30% of NodeSparse (65M of 216M) and 28% of BtreeNodeInsert (133M of 474M). Each costly goal's query was dumped and rewritten three ways, then solved by Z3 with seeds 0 and 1:

- **`sadd` opaque, its laws as axioms.** NodeHash:340 went from 7.0M to 8.7M. NodeSparse:542 and BtreeNodeInsert:666 gave up (unknown) at 600M.
- **An associativity axiom, either direction.** Z3 gave up at once.
- **The laws added beside the definition.** Within seed noise on 8 goals.

These goals are real searches, at 19k to 43k conflicts each, and hiding the definition took away what the solver used.

**What was done instead.** The cost goals had been falling through the Presburger stage, because it made one variable per syntactic call and so had no congruence. PR 1899 added case lifting for calls on `if`-chosen arguments, Ackermann congruence and a 1,000-variable cone, all only for goals over a clamped sum. PR 1914 read a sort constant defined as a buffer read as that read, and PR 1924 bounded wide congruence groups. Results: NodeHash 125M to 68M, NodeSparse 216M to 150M, and BtreeNodeInsert 474M to 371M after PR 1899. BtreeNodeInsert's leaf and inner step iteration goals went from 24M and 17M to 0.14M after PR 1914, and BtreeNodes' `seek` from 3.4M to 0.08M after PR 1924. Cost goals are now about 2.7M of NodeSparse and 11M of BtreeNodeInsert. docs/verifier.md describes the stage's handling of them.

**Checklist.** Nothing is relaxed or deferred: `sadd` keeps its definition, and every bound is proved as before. What remains above the files' costs before the bounds is goals that are not cost goals, tracked in [#2031](https://github.com/pia-language/pia-lang/issues/2031).
