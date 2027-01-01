---
name: pia-theories
description: Find why a Pia proof is slow, runs out of memory or grows with every change, and when one layer's internals are leaking into another's goals, extract a theory between them - a sort, abstract specs and triggered axioms, proved once by a model - so the upper layer reasons only through it. Use when `costly_goal` keeps firing, `--verify-stats` shows encode_ms or peak_rss_kib far above solve_ms, a module's proof time grows as it gains importers, or a client's goals mention another module's arrays.
---

# Extracting a theory from a slow proof

A goal about the top layer of a program should not have to carry the bottom layer. When it does, every goal above pays for every fact below: queries grow, encoding takes longer than solving, memory runs out, and one change low down re-proves everything. Splitting the one costly goal (the `pia-idioms` skill) treats a symptom. The rule here is Dean's (2026-12-03): **when proofs balloon, look for one layer's internals leaking into another's goals, and write a theory between them.** Prove the lower layer against the theory once; let the upper layer reason only through it ([docs/theories.md](../../docs/theories.md), ADR 0036).

This is the step past hiding a body. An `@opaque` spec stops Z3 unfolding a definition, but every argument it is applied to, a record's arrays and lengths, stays in the query. A theory replaces the representation: the layer's state becomes one value of an abstract sort, its operations become a few specs, and their meaning is a handful of axioms.

## 1. Detect

Measure at CI's limits, so a timeout does not hide a cost as a failure:

```sh
piac --verify --jobs=4 --solver-rlimit=1200000000 --solver-timeout=60000 \
     --verify-stats --goal-times --solver-cost f.pia
```

| Signal | Where | What it suggests |
| --- | --- | --- |
| `encode_ms` many times `solve_ms` | `verify-stats:` line | queries are large before Z3 sees them: a lower layer is encoded into every goal |
| `peak_rss_kib` in gigabytes, or the run is killed | `verify-stats:` line | the same, or array extensionality across many arrays (below) |
| `clauses=` large for few goals | `verify-stats:` line | a quantifier or a bit-blasted division in a shared spec |
| `costly_goal` on many goals of one module | lint warnings | one shared fact is expensive everywhere, not one goal |
| an importer's proof time grows when the imported module changes, though its own code did not | the proof benchmark, or two runs a commit apart | the importer's goals depend on the module's internals, not its contract |
| `the solver gave up` on a goal that only restates a callee's `ensures` | the goal report | the callee's state (arrays of arrays, path-merged records) floods the query |

Bucket `--goal-times` by the enclosing `let` to find the function, then look at one goal's query:

```sh
piac --dump-smt --solver-timeout=2000 --verify-only=f.pia:120 f.pia 2> q.smt2
```

Read what is in it. A leak looks like names from another module, `pool.free`, `node.keys`, `inner_ok`, `covers`, in a goal whose function never mentions them, or the same quantified definition repeated once per call. First check that a slow goal is true: a goal that gives up may simply be false, and no theory fixes that.

## 2. Decide

Try the cheap tools first, and stop at the first that fixes the numbers:

1. **A narrow lemma or helper** whose `ensures` is exactly the fact the caller needs. A loop body moved into a function whose contract is the loop's invariant took `BtreeRange` from 48 to 6 s.
2. **`@opaque` on the shared spec**, revealed with a `with f` clause only where it is needed (ADR 0063). `inner_ok` made opaque took `BtreeInsert` from 292 to 81 s; Pool's `ok` made opaque took an importer's trivial assert from 19 s to 0.3 s.
3. **A theory**, when the leak is a whole layer: the upper goals only need an abstract behaviour (a set of live blocks, a map's contents and size), the layer has several clients or several representations, and hiding bodies did not shrink the queries because the arguments remain. `Pia.Mem.BtreeMap` spends 131 s encoding to 8.5 s in Z3 because each map goal carries ten modules' node facts; that is the case for a map theory (#1087).

Making the wrong thing opaque can make proofs slower: other goals may need it. Measure each step.

## 3. Extract

1. **List what the upper layer uses.** Read its contracts and goals, not the lower layer's code. Write down each operation it calls and each fact it relies on. That list is the theory; anything not on it stays inside.
2. **Choose the carrier.** One `let sort` for the layer's state. Give parameters the exact machine types callers use (`u32`, not `int` with a conversion): a cast hides the term from the trigger.
3. **Write the operations as abstract specs and the facts as axioms.** When an operation needs something first, put that `requires` on its abstract spec: `let spec pop : (s : items) -> items requires count s > 0`. It is the step's guard, a goal wherever the step is taken, and its axioms and the functions that perform it state it too (`tests/verify/step_guards.pia`). An abstract spec takes no `ensures` (piac refuses it, since nothing would check it): that is an axiom. Each axiom gets a trigger that names the terms it relates, with no arithmetic in the trigger (`requires k1 = k + 1` and `@trigger(f k1, f k)` instead of `f (k + 1)`). Put no general laws in a theory (associativity, distributivity over machine integers): quantified laws slow every client. State the definitional cases as axioms and prove the rest as lemmas over the theory.
4. **Write a model** that proves every axiom. In Pia, `let model m : T = struct ... end`; for unbounded or mathematical carriers, in Lean with `let model m : T = by lean N` (the `pia-lean` skill). A theory with no model must be `@trusted` and shows in `--trust-report`: use that only for a foreign fact.
5. **Couple the lower layer to it.** Add a spec-only field of the theory's sort to the layer's record (codegen erases it). Write the coupling invariant as an `@opaque` spec, revealed with a `with` clause by the layer's own mutators, and restate every public contract in the theory's terms. Mark the record `@refines(T.s, view)` and each operation `@implements(T.f)` (ADR 0102): piac then writes and proves the postcondition that each does what the theory's function does, and an operation left out is an error (`tests/verify/refines.pia`).
6. **Rewrite the upper layer's contracts and invariants in the theory's terms**, and nothing else.

A small, complete instance: an allocator's users need only "which blocks are live", not its free stack.

<!-- example: layer.pia -->
```ocaml
let oom = type | OutOfMemory
let blk = int{0..63}

\ What clients need from an allocator, and nothing about how it works.
let theory Alloc = sig
  let sort heap
  let spec live : (h : heap) -> (b : blk) -> bool
  let spec take : (h : heap) -> (b : blk) -> heap
  let spec give : (h : heap) -> (b : blk) -> heap
  let axiom take_live (h : heap) (b : blk) (c : blk)
    ensures live (take h b) c = (c = b || live h c)
  let axiom give_live (h : heap) (b : blk) (c : blk)
    ensures live (give h b) c = (c <> b && live h c)
end

\ Proves every axiom once, then is sealed: clients see only the axioms.
let model bits : Alloc = struct
  let sort heap = u64
  let spec live (h : u64) (b : blk) : bool = ((h >> b) & 1) = 1
  let spec take (h : u64) (b : blk) : u64 = (h | (1 << b))
  let spec give (h : u64) (b : blk) : u64 = h & ~(1 << b)
end

\ The lower layer keeps the theory's value as spec-only state (erased by
\ codegen) beside its real representation, a free stack.
let pool = type { cap : usize; free : [u16]; pos : [u16]; top : usize; heap : Alloc.heap }

\ The coupling invariant: opaque, so only the pool's own mutators see it.
let spec ok (p : pool) : bool @opaque =
  p.cap <= 64 && len p.free = p.cap && len p.pos = p.cap && p.top <= p.cap
  && (forall (j in 0 .. p.cap). p.free.[j] < p.cap && p.pos.[p.free.[j]] = j)
  && (forall (s : blk). s < p.cap ==> p.pos.[s] < p.cap && p.free.[p.pos.[s]] = s
                                       && Alloc.live p.heap s = (p.pos.[s] >= p.top))

\ Contracts speak the theory's language.
let take_slot (p : borrowed inout mutable pool) : result blk oom
  requires ok p
  ensures ok p
  ensures (match result with
           | Ok b -> Alloc.live (old p.heap) b = false && p.heap = Alloc.take (old p.heap) b
           | Err _ -> p.heap = old p.heap)
  with ok
= if p.top = 0 then Err OutOfMemory
  else
    (let j = p.top - 1 in
     let s = p.free.[j] in
     p.top <- j;
     p.heap <- Alloc.take p.heap s;
     Ok s)

\ A client reasons from the axioms alone: no array, no quantifier.
let twice (p : borrowed inout mutable pool) : result unit oom
  requires ok p
= let a = take_slot p? in
  let b = take_slot p? in
  assert a <> b && Alloc.live p.heap a && Alloc.live p.heap b;
  Ok ()
```

```console
$ piac --verify layer.pia
...
layer.pia:11:5: proved: the model 'bits' meets the axiom 'Alloc.take_live' [smt]
layer.pia:13:5: proved: the model 'bits' meets the axiom 'Alloc.give_live' [smt]
21 proved, 0 failed, 0 skipped
```

`twice` proves `a <> b` from `take_live` alone: its query holds the heap values and one axiom, never `free`, `pos` or the quantified coupling. `--verify-stats` lists, per goal, the axioms it was given and the ones its proof used (`verify-stats-goal: ... used=Alloc.take_live`), which is how to see that a client reasons through the theory and that each axiom's trigger fires. `tests/verify/pool_alloc.pia` is the full pool, with `give_slot` and owners; `lib/Pia/Mem/Blocks.pia` is the same protocol modelled in Lean and refined by both `Pool` and `Slab`.

## 4. Costs belong in the theory too

When the upper layer states cost bounds (`costs`, ADR 0062), the lower layer's operations should promise theirs in the theory's terms, such as `costs less <= Pia.Math.Log.bits (size m)`, so a client bounds its own cost without seeing the representation. An interface or a concept's requirement may state `costs` like `ensures`, and importers count calls by it.

A module that keeps such a layer in its own state can list that state in its interface, `let steps : fixed Stack.items`, and other modules then prove against it with `Stack`'s axioms, without a handle to pass around (ADR 0144; `tests/modules/state_listed.pia`). One that hands out many such things, as a queue with two ends, has a state for each name, `let line (id : int) : mutable Chan.chan`, and its handles carry the name (`tests/verify/state_named.pia`). Where the handles go to several threads, the theory says which of them may take each step, `let side receiver = recv`, and piac proves of each promise that the others cannot undo it (`tests/verify/state_sides.pia`).

## 5. Measure again, and report

Run the same command as in step 1, before and after, and compare `cost=`, `encode_ms`, `solve_ms`, `clauses=`, `peak_rss_kib` and wall time for the module and for its heaviest importers. Wall time varies by about 15% run to run; `cost=` does not. A theory changes goal counts in every importer's report, so update their `CHECK: N proved` lines. If the numbers do not move, or you stop before they do, file a `performance` issue with the repro and both sets of numbers (CLAUDE.md) rather than leave it.

## Pitfalls

| Symptom | Cause | Fix |
| --- | --- | --- |
| `the precondition of 'T.pop' holds` fails at an `ensures`, though the body checks the guard | a contract takes a step only where the contract itself shows its guard | say it in `requires`, or in an `ensures` before: `ensures result ==> T.count (old s) > 0`, then `ensures result ==> s = T.pop (old s)` |
| the coupling postcondition gives up, with the hint `'ok' is opaque here` | `with ok in e` reveals inside `e` only, not for the function's own `ensures` | put `with ok` as a clause after the contracts |
| an opaque spec of a record no longer holds after writing a spec-only field | an opaque spec of a record is a new term after any field write | re-assert it with `with` after the write, and add `p.heap = old p.heap` to mutators that leave the heap alone |
| a client goal does not see an axiom | its trigger never matches: arithmetic in the trigger, or a converted parameter | trigger on plain terms of the caller's exact types |
| a model proves axioms that say nothing | the sort's type has no value, so any axioms hold | piac checks this and reports it; give the sort a type with a value, or `@witness(e)` (ADR 0102) |
| `the axiom 'T.a' can apply` fails | its `requires` never holds, so every model meets it and it says nothing | fix the `requires`, or give the model a value the axiom speaks of; to say that something never happens, write `ensures false` |
| `trivial_model`: the theory does not tell the values of its sorts apart | its axioms hold when each sort has one value, so a proof from them may say nothing | add the axioms that make values differ, or say it is meant, `let theory T @allow(trivial_model) = sig`, which the trust report lists |
| `unpinned_model`: a Lean model names no Lean term | the proof may give any value, so it shows only that the axioms can be met | `by lean N with f = "Real.sin"` for each function that matters, and `rfl` for each at the end of the Lean value; or `let model m : T @allow(unpinned_model) = by lean N` |
| a theory meant to stay open (portable, any conforming peer) says too much after an axiom is added | nothing states what must not follow | a lemma marked `@refutable`, on a line of its own before `let lemma`, with one `ensures` and `= ()`: it proves by a model where the claim is false, and fails when the claim follows |
| two theories cannot share a sort | not supported yet | theories that take theories as parameters are designed (ADR 0129) |
| a false goal over theory axioms "gives up" instead of a counterexample | axioms over buffers run without MBQI, and a theory whose models are infinite has no finite counterexample | try the goal in the model (piac does for complete witnesses), or check it at small values in `pia repl` |
