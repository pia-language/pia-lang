# 121. Operation counts are bounds too: a counter is a metaprogram that matches the syntax it counts, piac works out bounds and invariants from the code and writes the Lean proofs of their recurrences, and `@advisory` lets a bound warn instead of fail

Date: 2026-12-08

Status: Accepted (2026-12-08, with Dean's answers below). Extends [ADR 0062](0062-cost-bounds-in-contracts.md) and [ADR 0061](0061-lean-proved-facts.md), section 3. The design was reviewed as a visual document first: [Operation-count bounds](https://claude.ai/artifact/NQNcHCY66Rq9KcUdUoeiYs).

## Context

Dean asked (2026-12-07) whether Lean could prove a function's complexity from the operations it does, such as swaps, reads and writes, counted from the actual code, and whether such bounds could be advisory rather than hard constraints.

Most of this exists. [ADR 0062](0062-cost-bounds-in-contracts.md) bounds what a function spends on a named counter, `costs c <= e`, with the spec-only `spent c` carried through loops, and proves it with Z3. Its counters are `iterations`, `calls`, and a function, function parameter or concept requirement, each call of which counts one. Steps 1 to 4 are built: `Pia.Core.Algo.BinarySearch` proves C++'s "at most log2(n) + 1 comparisons", and `Pia.Mem.Vec` proves its push amortised. [ADR 0061](0061-lean-proved-facts.md) sends lemmas and theory models to Lean, and its section 3 plans closed forms and `O(...)` claims for recurrences; that step is not built.

Four things are missing:

1. **Counting operations that are not calls.** A load of a buffer element, a store, or a compare written as `<` is not a call of a function the program names, so no counter can count it today. Swaps and compares are calls, but of different functions in different modules, so one bound cannot cover them all.
2. **Bounds from the code.** Today the author writes both the bound and the `spent` invariants that prove it. Insertion sort with `costs swap <= len xs * (len xs - 1) / 2` proves in 0.35 s with today's piac, but only with two hand-written invariants; without them it fails with a counterexample, because a loop forgets `spent`.
3. **Recurrences.** A recursive function's cost is a recurrence. Z3 can check that the code follows one, a call at a time, but cannot solve it.
4. **An advisory bound.** Every `costs` clause is a hard contract. A bound that Z3 cannot prove yet, or that rests on a Lean proof not written yet, fails the build.

## Decision

### 1. A counter is a metaprogram that matches the syntax it counts

There is no fixed set of operation kinds, and the compiler special-cases no operation (Dean, 2026-12-07). A counter is a metaprogram whose result type is `counter`: given one node of a function's expanded body, it returns that node's weight, usually 0 or 1. It matches code by its shape with quoted patterns ([PR #1085](https://github.com/pia-language/pia-lang/pull/1085), "Matching code" in [meta.md](../meta.md)):

```ocaml
(* lib/Pia/Cost.pia *)
let meta reads (b : syntax) : counter = let (e) =>
  match e with
  | `( $x.[$_] ) -> if x = b then 1 else 0     (* a load of b's element *)
  | _ -> 0

let meta writes (b : syntax) : counter = let (e) =>
  match e with
  | `( $x.[$_] <- $_ ) -> if x = b then 1 else 0
  | _ -> 0

let meta compares : counter = let (e) =>
  match e with
  | `( $_ < $_ ) -> 1
  | `( $_ <= $_ ) -> 1
  | `( less $_ $_ ) -> 1
  | _ -> 0
```

A clause names a counter applied to its arguments: `costs Pia.Cost.reads xs <= 2 * len xs * len xs`. A module may define its own, such as `swaps` matching its `exchange`, or `bytes_copied`.

- **Which nodes.** Every expression node of the body after expansion, once each, where it runs. Operators are already calls of builtins there, and a pattern's operators are expanded the same way, so `` `( $_ < $_ ) `` matches `lt a b`. The target of `x.[i] <- v` is part of the assignment, not a read. Spec code, contracts, `assert`s and lemma calls are never visited, as `spent` never counts them today.
- **Counting.** A pass after expansion runs each counter a module's clauses name over every body that needs it and annotates each node with its weight. IRGen adds the weight to `spent` where the node runs, as `countCall` adds one today. Counts are of the program as written, before optimisation, and are events, not time ([ADR 0062](0062-cost-bounds-in-contracts.md), section 2).
- **Callees.** A call adds the callee's bound on the same counter, with its arguments substituted: `reads xs` in the caller is the callee's `reads ys` when `xs` is passed as `ys`. A callee with no bound and no loops or recursion gets one inferred from its body, as today. A counter is **anchored** when every arm that can return a non-zero weight compares a matched piece of code with one of its parameters, as `reads b` does. A callee that is handed none of an anchored counter's arguments, nor a view of them, adds 0 with no clause, decided from its signature as for a function parameter counter today. An unanchored counter, such as `compares`, needs a bound from every callee that can reach it, as `calls` does.
- **Interfaces.** A clause in an interface names its counter by qualified name, and the interface hash covers the counter's definition, so importers agree on what is counted. A counter is exported like any metaprogram ([meta.md](../meta.md#top-level-calls)).
- **Soundness.** The counter defines the unit, and the proof is about that unit. A wrong counter makes a bound about the wrong thing, never a false proof.

`iterations`, `calls` and function counters keep working unchanged. Moving `iterations` and `calls` into the prelude as counters is a later step (below), and it changes no bound.

### 2. piac works out bounds and writes the invariants

A new pass, out of `IRGen.cpp`, reads each costed function's counted IR:

- **Trip counts** from `for i in lo .. hi` ranges, and from a `while` loop's `decreases` measure with its invariants' bounds on it.
- **Sums** of a body's weights over those trips, in closed form for polynomial sums, with `Pia.Math.Log` for halving loops.
- **Lockstep.** When every path through a loop body adds at most k to counter A for each one it adds to a counter B that already has an invariant, A is bounded by k times B's term. A binary search's reads follow its compares at no new proof cost.
- **Recurrences** for recursive functions (section 3).

From these it writes the `spent` invariants for each loop into the IR, and Z3 proves them like any invariant. Extraction is untrusted: everything it writes is a goal, so a mistake in it can make a bound fail to prove, never pass falsely.

piac **suggests bounds and writes invariants; it never writes a bound into an interface** (Dean, 2026-12-07). `piac --emit=costs` prints the bound it found for each function and counter, and the language server shows it as an inlay hint with an action that inserts the clause. An interface holds only bounds the author wrote, since interfaces are explicit and hashed, and a bound inferred afresh on every edit would change importers' contracts without anyone writing it.

### 3. Recurrences go to Lean

For a recursive function with `decreases`, extraction writes its cost as a recursive spec function, such as `merge_sort.less n = if n < 2 then 0 else merge_sort.less (n / 2) + merge_sort.less (n - n / 2) + (n - 1)`. Z3 proves that the code follows it, one call at a time, as ADR 0062 section 4 does for a recurrence the author wrote.

`piac --emit=lean` then writes, beside the recurrence, the statements its clauses need: a closed form, such as `merge_sort.less n <= n * clog2 n`, which callers' hard bounds can use, and an asymptotic claim, written `costs less in O(len xs * log2 (len xs))` and stated with Mathlib's `IsBigO` at infinity. **piac writes the proofs of the statements it generated, and drives Lean to check them** (Dean, 2026-12-08). A recurrence piac extracted has a known shape, so piac emits a proof beside each statement, `Costs.lean` next to `Statements.lean`:

- a closed form by strong induction on the measure, each step closed by a ladder of tactics tried in order (`omega`, `simp` with the `Pia.Math.Log` lemmas, `nlinarith`, `grind`), with the induction hypothesis instantiated at each recursive call's argument;
- an `O(...)` claim from Mathlib's Akra–Bazzi theorem, with its side conditions (the split sizes, the polynomial growth of the non-recursive term) discharged by the same ladder;
- a linear or polynomial recurrence of a loop nest summed in closed form by `Finset.sum` lemmas.

`pia_lean_proof` checks the generated proof first and writes the receipt from it, so a cost bound piac extracted needs no hand-written Lean. `piac --lean=<path to lean>` does the same outside Bazel, for a machine with the pinned toolchain, and still never runs inside `--verify`, the REPL or the language server: proving reads receipts, as ADR 0061 decided, so the edit loop does not wait on Lean. When a generated proof fails, the report names the step and the tactic that gave up, and the author or an agent writes that proof in a `Proofs.lean`, which `pia_lean_proof` then uses for that statement only; until then the bound is an error, or a `cost_advisory` warning on an `@advisory` clause. A proof piac writes is not trusted: Lean's kernel checks it like any other, and the receipt records the same axioms. An `O(...)` claim is published and proved, but no goal can use it, since contracts are about concrete runs. This is ADR 0061's step 5, built here.

### 4. `@advisory` lets a bound warn instead of fail

A `costs` clause stays a hard contract by default ([ADR 0004](0004-strongest-guarantee-by-default.md)). **`@advisory` on the clause** is the explicit opt-in, clause by clause, and it is carried into the interface (Dean, 2026-12-08). It adds no keyword:

```ocaml
let probe (k : type where Hash k) (ks : [k]) (tags : [u8]) (m : usize) (x : k) : usize
  requires table ks tags m
  costs Pia.Cost.reads tags <= len ks - bucket (hash x) m
  @advisory costs Pia.Cost.reads tags <= far tags + 1
= ...
```

An advisory clause is proved like any other, by Z3 on a budget of its own so it never slows a build, and by Lean where it needs Lean. Only an unproved result changes:

| Outcome | Hard `costs` | `@advisory costs` |
| --- | --- | --- |
| Z3 proves it, or a Lean receipt matches | proved | proved, and callers may use it |
| The solver gives up | error | warning `cost_advisory` |
| Z3 finds a counterexample | error | warning `cost_advisory`, with the counterexample |
| No Lean receipt, or a stale one | error | warning `cost_advisory` |

- **A counterexample is always a warning** (Dean, 2026-12-07). piac does not replay it to tell a false bound from a weak invariant.
- **A proved bound never rests on an unproved advisory one** (Dean, 2026-12-07). A caller whose hard bound adds an advisory bound that did not prove fails with an error naming the callee, such as "the cost of `top_k` on `less` rests on the advisory bound of `sort`, which is not proved; prove it, or mark this clause `@advisory`". A caller accepts it only by marking its own clause `@advisory`, so the weakening is written at every level it reaches.
- **It is visible everywhere a bound is published.** `--verify-stats` counts `advisory=` and `advisory_unproved=`; `--trust-report` lists unproved advisory bounds beside trusted axioms; the certificate records each clause as proved, `lean` or advisory; the REPL and the language server report the warning.
- **Measured.** For an unproved advisory bound, contract-driven tests ([ADR 0056](0056-tests-generated-from-contracts-and-theories.md)) can count at run time and report it as measured over their inputs: evidence, listed as such, never a proof.

Advisory bounds are for bounds whose proof is on its way (a Lean lemma not written yet, an invariant the data structure does not keep yet) and for documentation an author wants checked as far as it can be. Expected-case costs, such as linear probing's average probe length, are claims about random inputs and stay benchmarks: a count is a worst-case bound.

## Checklist ([README](README.md#before-you-propose-an-adr))

- **Strongest guarantee by default.** Every `costs` clause is hard unless it says `@advisory`, and no proved bound can rest on an unproved one.
- **No version numbers.** The steps go into a later minor release, whichever the roadmap's ordering puts them in.
- **Deferred steps.** Moving `iterations` and `calls` into the prelude is deferred; until then they work as today, so nothing ships weaker than its name. Each built step ships whole: no step leaves a counter that counts less than its definition says.
- **No workarounds in public APIs.** Counters are library definitions through a general mechanism, not new builtins (Dean's no-new-builtins rule, [#487](https://github.com/pia-language/pia-lang/issues/487)).
- **Benchmarks.** None promised. Each step's proof cost is tracked by the proof benchmark (ADR 0032, ADR 0099), and costed library files join its corpus.

## Consequences

- Any operation can be counted and bounded, by a counter the library or the program writes, and the compiler stays free of special cases.
- Authors write bounds, not `spent` invariants, for loops whose trip counts are visible; the existing hand-written invariants in `Pia.Core.Algo` and `Pia.Mem.Vec` can be removed as extraction proves them.
- Divide-and-conquer bounds get proved closed forms and `O(...)` claims, with proofs piac writes, so `docs/cpp-std.md`'s complexity clauses become proved.
- Advisory bounds give a way to publish a bound before its proof is finished, without weakening any proved one.
- New syntax: the `counter` result type for metaprograms, `@advisory` on a `costs` clause, and `costs c in O(e)`. New flags: `--emit=costs`, and `--lean` to check generated Lean proofs outside Bazel. New lint: `cost_advisory`. A migration rule is not needed: every program piac accepted means the same.
- The extraction pass is new code with no trust attached, but its quality decides how often an author still writes invariants by hand.
- A counter that is not anchored makes every callee state a bound on it, which is the price of counting something any function can do.

### Implementation order

Each step is a PR with tests, docs and skills.

1. **Quoted patterns in a metaprogram's `match`**: PR #1085.
2. **Counter metaprograms**: the `counter` result type, the pass that weighs each node, `spent` updated by weight, callee bounds with arguments substituted, anchoring, counters in interfaces by name and hash (`tests/verify/cost_counters.pia`, `tests/meta`).
3. **`Pia.Cost`**: `reads`, `writes`, `compares`, `allocs` and `hashes`, with `Pia.Core.Algo.BinarySearch` bounding its reads.
4. **`@advisory`**: the goal class and its budget, `cost_advisory`, the caller rule, `--verify-stats`, `--trust-report`, certificate lines, the REPL and the language server.
5. **Extraction**: trip counts, sums, lockstep, the written invariants, `--emit=costs` and inlay hints; insertion sort and the searches lose their hand-written `spent` invariants.
6. **Recurrences to Lean**: the extracted recurrence, the follows-recurrence goal, closed forms and `O(...)` statements (ADR 0061, step 5), with merge sort and heap sort first.
7. **Generated Lean proofs**: `Costs.lean` with the induction and Akra–Bazzi proofs and the tactic ladder, `pia_lean_proof` taking a generated proof before a hand-written one and `--proofs` optional, `piac --lean`, and the report naming the step that failed.
8. **Library bounds**: `Pia.Core.Algo`'s sorts and searches in every counter, the hash maps' probes, and the B+ tree's insert with its height lemma in Lean; `docs/cpp-std.md` updated.
9. **Measured**: contract-driven tests count at run time for unproved advisory bounds.
10. **`iterations` and `calls` as prelude counters**, with no bound changing meaning.

## Answers to the open questions

Dean answered on decision cards and in the thread:

1. **Kinds** (2026-12-07): no fixed set. "A metaprogram should be allowed to count specific operations from the syntax instead of special-casing operations." Matching arbitrary syntax also serves DSL identities, such as a sort after a sort or a negation of a negation, and a regular expression library that simplifies at compile time, so it was built first, as PR #1085.
2. **A proved bound on an unproved advisory one** (2026-12-07): no; the caller's goal fails and names the callee.
3. **A counterexample to an advisory bound** (2026-12-07): always a warning.
4. **Writing bounds** (2026-12-07): piac suggests bounds and writes the invariants; interfaces hold only written bounds.
5. **Marking a bound advisory** (2026-12-08): `@advisory` on the clause.
6. **Lean proofs** (2026-12-08): piac generates the Lean proofs of the statements it generated, as well as the statements, and drives Lean to check them and write the receipt; hand-written Lean is the fallback when a generated proof fails.
