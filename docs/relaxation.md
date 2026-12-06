# Relaxing a callee to what its caller needs

A caller's contract says what the caller must do, and nothing more. When `b` calls `a`, `b`'s proof uses `a`'s `ensures` only to establish `b`'s own, so whatever `a` guarantees beyond what `b`'s contract needs is a guarantee nobody inside `b` looks at. Dean put it this way (2026-12-03):

```text
let a (x) (y) : z ensures ...
let b (x) : y requires ... ensures ...
= a x x

let r = b 1
```

> It seems b's post-conditions trump a's postconditions, and therefore we can be more aggressive with optimisations in the body of b. In fact, we should be able to relax most of the constraints to allow for more aggressive optimisations.

This page makes that precise, proves it sound in Lean ([`tests/lean/Relax.lean`](https://github.com/pia-language/pia-lang/blob/main/tests/lean/Relax.lean)), and says where it is safe, where it is visible, and how it fits the optimiser Pia already has. [ADR 0107](adr/0107-relaxing-a-callee-to-its-callers-contract.md) records the decisions and the build order.

## The idea, across domains

Relaxation is not about any one kind of guarantee. Whenever a callee promises more than one caller needs, the gap is room the compiler can use at that call, and the same rule decides whether it may. Dean asked (2026-12-03) for it to be framed that way, with DSLs and networking in mind, and not around floats.

The canonical case is non-determinism a caller tolerates by design (Dean, 2026-12-03). A caller that asks for some element of a set, a sample, any free worker, or the first reply among replicas, has a contract that allows many results. Inside it, the callees need not be deterministic, ordered or reproducible, so the compiler may use clones that are not:

```text
let first (s : set u64) : u64
  requires size s > 0
  ensures result = min_elem s           \ deterministic: always the smallest
= ...

let pick (s : set u64) : u64
  requires size s > 0
  ensures member s result               \ any element will do
= first s
```

`first` is deterministic because some caller needs the same answer every run. `pick` does not: a clone that returns whatever element is cheapest to reach, or one drawn at random, meets its contract. `relax_any_choice` proves this holds for a clone that makes choices, whatever it chooses, and `Sample` is the example above in the Lean model. The same shape covers a parallel reduction combined in whatever order threads finish (`spread`), iteration over a hash set in bucket order, work stealing, and a request sent to several replicas where the first reply wins.

What `pick`'s contract does not say is what it does not get. If a caller needs a *uniform* sample, that is a property of the distribution over many runs, not of one run, and relaxation does not keep it (condition 1 under "Is there always a relaxation path?"). Such a caller states its randomness in the contract, as a function of an explicit random source with the distribution proved of that function, and then the clone must be a function of the same source too.

The same rule covers every other kind of slack:

| Where | The callee promises | The caller needs | A relaxed clone at that call |
| --- | --- | --- | --- |
| Sampling | `first` returns the smallest element | `pick` needs any element | the element cheapest to reach, or a random one |
| A query in a DSL | `scan` returns rows in table order | `group by` needs the bag of rows, since its fold forgets order | a fork-join scan, parts in whatever order they finish |
| A query in a DSL | `sort_by` is stable: rows with equal keys keep their input order | rows ordered by key, ties in any order (SQL's `ORDER BY`) | an unstable, parallel or radix sort |
| A query in a DSL | `distinct` keeps the first occurrence of each row, in input order | the set of rows | a hash-based `distinct` in any order |
| Networking | `write_frame` writes each frame and flushes it | the stream holds the header and then the body when it returns | one `writev` for both, with no flush between them |
| Parsing | `parse_request` returns the position and text of the first error | any error becomes a `400` | a clone that never builds the error's text |
| A container | `insert` keeps the B+ tree balanced after every call | the final map holds every key | inserts batched, rebalanced once |
| Floats | `dot` is the in-order IEEE sum, bit for bit | the score within `0.001` of the real dot product | a reassociated, vectorised sum |
| Dean's own | `a x y` for any `x` and `y` | `b` calls `a x x` | `a` specialised to `x = y` |

Two more, as Pia:

```text
let sort_by (rows : [row]) (key : row -> u64) : unit
  ensures sorted_by rows key && stable_perm (old rows) rows key   \ equal keys keep their order
= ...

let top_scores (rows : [row]) : unit
  ensures sorted_by rows score && perm (old rows) rows             \ ties in any order
= sort_by rows score

let write_frame (s : stream) (f : [u8]) : result unit io_error
  ensures (match result with Ok -> contents s = old (contents s) ++ f && flushed s | Err _ -> true)
= ...

let respond (s : stream) (h : [u8]) (b : [u8]) : result unit io_error
  ensures (match result with Ok -> contents s = old (contents s) ++ h ++ b | Err _ -> true)
= write_frame s h?; write_frame s b
```

`sort_by` promises stability because some callers need it; `top_scores` does not, so its proof would go through as well with an unstable sort, which costs less. `write_frame` flushes because a caller sending a heartbeat needs the frame on the wire; `respond` only states what the stream holds afterwards, so a clone that gathers both frames into one `writev` meets its contract. In each case `sort_by` and `write_frame` stay as they are for their other callers. So the optimisation is the same every time: at one call, use a clone of the callee whose contract is weaker, as long as the caller still proves.

### The SQL case: order that a later fold throws away

Dean's SQL example (2026-12-03) is where this pays most. A `select` with a filter feeds a `group by`:

```text
let scan (t : table) (p : row -> bool) : [row]
  ensures result = filter p (rows t)                  \ in table order
= ...

let totals (t : table) (p : row -> bool) : map key u64
  ensures result = group_count (bag (filter p (rows t)))
= fold_group (scan t p)
```

`scan` promises the rows in table order, because a query with `order by` or a cursor needs it. `totals` does not: its contract is about the bag of rows (the SQL milestone's relational algebra has bag semantics, ADR 0082), and the grouping is a fold whose result depends only on that bag. So the demand on `scan` at this call is "the same bag of rows", and a clone of `scan` that splits the table across a fork-join `spread`, filters each part on its own core, and hands the parts back in whatever order they finish meets it. No merge to restore order, no ordered channel, no barrier per chunk: the internal guarantees the strict `scan` keeps cost synchronisation, and none of it is needed here.

The condition is on the fold, and it is a proof, not a hope: `fold_group` must give the same result for every order of the same bag. For `count`, `sum` over integers, `min` and `max` that is a lemma about a commutative monoid, proved once per aggregate in the library. For `sum` over floats it is false bit for bit, and the float row of the table applies: the clone is allowed only if the query's contract states a tolerance, or the caller carries `@relax` and accepts other bits. A fold that is not order-independent, such as `string_agg` without `order by`, makes the relaxation visible, and `@relax` (or SQL's own statement that the order is unspecified, which the DSL turns into `@relax` on the query) is what allows it.

The same reasoning goes up the plan. `group by` itself returns a map whose iteration order the query does not promise, so the hash aggregation inside it may be partitioned and merged in any order too, and a join feeding it may emit matches in whatever order its partitions finish. Each operator keeps its strict form for the callers that need order, and gets an order-free clone where the demand above it is a bag.

### Floats

The float case is the one that started it: a strict `dot` inside a `score` whose contract is a tolerance. `score`'s proof goes from `dot`'s exact result to its tolerance through the rounding-error bound of the in-order sum, and that bound holds for every order of summation (ADR 0038), so a clone of `dot` compiled under `@fp(reassoc, contract)` meets `score`'s contract and vectorises. It is one row of the table, not the design.

Dean's own example has the other half. `b` calls `a x x`, so a clone of `a` for `b` may also assume `x = y`: a stronger precondition, from what `b` knows at the call. Everything the optimiser can do with a proved fact (ADR 0098), and every match arm a probe can rule out (#685), it can then do inside the clone.

## Definitions

Write a contract as a pair `(pre, post)`, with `post v r` relating an argument `v` to a result `r`. A result may carry the memory a call leaves and the trace of what it did, so "result" covers effects too.

**The call rule.** At a call `a v` with continuation `k` (the rest of `b` after the call returns `r`), the verifier proves `pre_a v`, a termination goal when the call is within a cycle of the call graph, and then the rest of `b` assuming `post_a v r` for a fresh `r` ([verifier](verifier.md), `stepCall`). In the Lean model this is `wpT`, as in `CallRule.lean`.

**Demand.** What the rest of `b` needs of the call's result, to establish `b`'s postcondition `Q`, is

```text
demand_b(r) = wpT (k r) Q
```

the weakest precondition of the continuation. It is the precise form of "what is observable through `b`'s contract".

**Subsumption.** `b`'s contract subsumes `a`'s at the call when `a`'s postcondition entails the demand:

```text
forall r, post_a v r ==> demand_b(r)
```

Whenever `b` proves against `a`'s real contract, this holds (`post_entails_demand`). The gap between `post_a` and `demand_b` is what the optimiser may use.

**A relaxation** of `a` at `b`'s call is a contract `D = (pre_D, post_D)` that is weaker than `a`'s where `b` calls it:

```text
pre_D v ==> pre_a v                      \ D may assume more: b's context at the call
pre_D v && post_a v r ==> post_D v r     \ D promises less
```

That is, `a`'s contract refines `D`, in the sense of `CallRule.lean`'s `Refines`. It is used only if `b` proves with `D` in place of `a`'s contract at its calls. That check is **the subsumption goal**, and it is an ordinary proof of `b`, run again with a different contract at one call.

**A clone** is a fresh function `c` that `b` calls instead of `a`, whose body is proved against `D`, with `a`'s place in the termination order (its rank among the call graph's cycles and its `decreases` measure).

## What is proved

[`tests/lean/Relax.lean`](https://github.com/pia-language/pia-lang/blob/main/tests/lean/Relax.lean) models the call rule as `CallRule.lean` does, with values of any type, and proves:

| Theorem | What it says |
| --- | --- |
| `relax_verified`, `relax_sound` | If the program is verified, `b` proves with `D` in place of `a`'s contract, and a fresh clone proves `D` at `a`'s place in the termination order, then the program where `b` calls the clone is verified. Every function keeps its contract: `b`, and every other caller of `a`, which still calls `a`. Each function called within its precondition returns. The result is again a verified program, so relaxations compose, one call edge at a time. |
| `identity_relaxes` | `a`'s own body is always a clone for any `D` that `a`'s contract refines. Relaxation never makes a proof fail: the compiler can always fall back to calling `a`. |
| `relax_iff_demand`, `post_entails_demand` | At one call, `D` proves `b` exactly when `pre_D` holds at the argument and `post_D` entails the demand. So the weakest `D` is the demand itself, and `a`'s own `ensures` always entails it. |
| `no_weakest` | With two calls there is no weakest relaxation. Two relaxations each prove `b`, one giving the whole error budget to the first call and one to the second, and their join, which gives it to both, does not. The compiler has to choose a split. |
| `functional_invisible` | If `b`'s contract determines its result (and so its effects), the relaxed program returns exactly what the original did. |
| `relax_visible` | If it does not, the relaxed `b` can return another value that also meets its contract: 0 where the original returned 5, under `ensures result >= 0`. `Visible.is_instance` shows this is a real instance of `relax_verified`, not a broken one. |
| `in_place_unsound` | Relaxing `a` itself, instead of a clone, breaks another caller of `a` whose contract needs `a`'s full `ensures`. |
| `stale_fact` | The clone's result need not meet `a`'s `ensures`, so any fact emitted at the call from `a`'s contract would be false. |
| `boundary_complete` | Every implementation proved to meet a boundary contract `B` is one relaxation away, at the boundary's call. With `relax_sound`, the programs relaxation can reach are exactly the programs proved to meet `B`. |
| `oracle_sound`, `oracle_verified`, `unsound_oracle_breaks` | A pipeline that takes candidates from any source and keeps the first one a sound oracle accepts keeps every contract, whatever was suggested, and leaves a verified program for the next call. An oracle that accepts without checking does not. |
| `relax_any_choice`, `Sample.sample_verified`, `Sample.sample_differs` | A clone that makes choices (samples at random, races threads, follows a hash seed) is a family of bodies, one per choice. If each proves `D`, the program is verified whatever is chosen. The example relaxes a deterministic "first element" to random sampling where the caller needs any element, and two choices give two results, both within its contract. |
| `partial_clone_diverges`, `diverging_clone_rejected` | A clone proved only for partial correctness may never return, and `b` with it. The termination goal the verifier already raises rejects such a clone. |

The model is deliberately small, as `CallRule.lean`'s is: one parameter and one result per function, bodies as trees of calls with Lean functions as continuations. It is faithful to the call rule, which is all the theorems are about. Loops, buffers and floats are not modelled; they are what the subsumption goal and the clone's proof are about, and those are ordinary goals the verifier proves. Values in the model are of any type, so a state that includes a stream's contents, a buffer or a map's model is covered by the same theorems: they hold for effects exactly as far as contracts describe those effects as state, which is condition 5 below.

## When it is sound

The theorems give five conditions, and each is a rule for the compiler.

1. **Clone, never change `a` in place.** `a` has other callers, and an exported `a` has callers the compiler never sees (`in_place_unsound`). The clone is a private function in `b`'s object. In a whole-program build that sees every caller of a private `a`, and relaxes all of them with the same `D`, the clone can replace `a`; that is the same theorem applied to every call edge.
2. **`b` is proved again against `D`.** The subsumption goal is the soundness argument, not a heuristic. Only the goals that come after the relaxed call in `b` depend on the call's result, so only those are proved again, and the proof cache keeps them (ADR 0032).
3. **The clone is proved against `D`, and terminates.** It takes `a`'s rank and `decreases` measure. A clone whose body needs another measure is not a candidate. Calls within a recursive group are not relaxed at first: the theorem allows it, but finding `D` for a cycle is a fixed point, and nothing yet needs it.
4. **Facts at the call come from `D`.** ADR 0098's facts in `b` that rest on goals proved again cite the new goal ids, and a callee's `ensures` at its call sites (#684, ADR 0076 section 6) is the clone's `ensures`, not `a`'s (`stale_fact`). An `llvm.assume` of `a`'s stronger `ensures` after a call to the clone is undefined behaviour in LLVM.
5. **Effects are observed through what contracts say about them.** A relaxation may change an effect only where every contract that observes it still holds. An effect that a theory models as state is observed through that state: a stream's contents (ADR 0050, and the TCP and HTTP/2 theories of the embedding and networking milestone), a buffer's final contents, a map's model, a file's bytes after `fsync` in 0.3.0's block theory. So a clone that writes the same bytes with one `writev` instead of two writes and a flush leaves the stream in the state `respond`'s contract describes, and nothing that proves against that contract can tell them apart. The theory decides what is observable, which is why it must be honest: TCP's stream has no message boundaries, so coalescing writes relaxes nothing anyone can see, while a datagram socket's theory makes each send its own observation, so it cannot be coalesced. An effect no contract models is observed exactly: an `extern` whose contract says nothing of what it does, an atomic outside a protocol (ADR 0053), module state without an invariant. A call that performs one keeps `a`'s postcondition, though its precondition may still be strengthened, since a clone with the same body and more facts does the same thing. What no contract can state, such as timing and latency, is not preserved (condition 1 under "Is there always a relaxation path?"): a caller that needs its frame on the wire before it returns says so in its contract, for example that the stream is flushed, and then the flush stays.

Erased calls, lemma calls and calls in contracts, run no code, so nothing is relaxed there. A contract that mentions `a` still means the original `a`: the clone is a new name.

## When it is visible

`b`'s contract is preserved either way. What changes is whether anything else is.

- **Invisible: a stronger precondition.** A clone with `a`'s body, its `ensures` unchanged, and `b`'s context at the call as extra `requires` computes what `a` computes on every argument `b` passes. It is ADR 0098 and #685 applied to a copy specialised for one caller, which generalises #685's specialisation for constant arguments.
- **Invisible: a functional caller.** When `b`'s contract determines its result, a relaxed `b` returns what the original did (`functional_invisible`), so any relaxation is an optimisation in the ordinary sense. The usual gain is dropping work in `a` that only establishes something `b` never uses.
- **Visible: everything else.** When `b`'s contract allows more than one result, the relaxed `b` may return a different one (`relax_visible`): `top_scores` may order tied rows differently from run to run of the compiler, a query may return its rows in another order, an allocator may hand out another free block, a reassociated `dot` returns other bits. Each is within `b`'s contract, and each is a change a person can see in the program's output. Pia's default is the strongest guarantee, and ADR 0004 says a weaker one must be asked for in the source. So a visible relaxation needs an opt-in.

The opt-in is an attribute on the caller, `@relax` (Dean, 2026-12-03). It lets the compiler use relaxed clones of `b`'s callees at `b`'s calls, where `b` still proves, and nothing else; it says nothing about any one domain. An author who wants `top_scores` fast writes `@relax` on `top_scores`, and `sort_by` stays stable for everyone else. A DSL whose construct means a multiset, such as a query without a total order, generates `@relax` on the function it expands to. For floats, `@relax` is the per-caller form of the licence ADR 0012 lacks: `@fp` on `dot` would weaken it for every caller, and `@relax` on `score` does not touch `score`'s own operations, which stay strict unless `score` also carries `@fp`.

## Where relaxed code comes from

The optimiser does not invent code. Each call has a short list of candidate clones, and `a` itself is always the last (ADR 0107, section 5, gives the order):

1. **Alternatives declared beside `a`.** A function marked `@relaxes(a)`, with its own contract and body, which the author of `a`'s library or DSL offers as a cheaper implementation of something weaker: an unstable `sort_by` beside the stable one, a coalescing writer beside the flushing one, a hash `distinct` beside the ordered one, an `exp` to `1e-3` beside the one to `1e-7`. A DSL's metaprogram generates them with the construct, because the DSL's author is the one who knows which weaker meanings its operators have. Hints from `pia-relax` ([ADR 0108](adr/0108-relaxation-hints-from-a-tool-written-in-pia.md)) are the same thing for one call, `@relaxes(b, a)`. Each is checked like any clone: the subsumption goal at the call, and its own goals.
2. **A context clone.** `a`'s body with `b`'s call-site facts as `requires`. Invisible, on at `-O1` and above.
3. **A licensed clone, for float code.** `a`'s body under `@fp(reassoc, contract)`, with each float `ensures` replaced by the bound the verifier derives for the licensed body (ADR 0038, F6). It is the one kind of alternative the compiler derives by itself, because the float theories already say what reassociation changes.
4. **A pruned clone.** For a functional caller, `a`'s body with the parts that only establish an `ensures` the demand does not need removed, such as the error text `parse_request` builds for a caller that only answers `400`. Later, since it needs a way to name what a clone may drop.

An alternative may call only proved code and the trusted items `a` itself already rests on. A coalescing writer may call the same `writev` binding the flushing one could, but no alternative can bring in an `extern` with a convenient contract that the original program never trusted.

With two or more relaxed calls in `b` there is no weakest choice (`no_weakest`), so the compiler does not search. It tries candidates call by call in program order, keeps the first whose subsumption goal proves, and moves on, so a build is deterministic and its cost is bounded by a probe budget like #685's. An author who wants a different split states it, by giving the slack to one call with an intermediate `let` and its own contract: a share of an error tolerance, or the freedom to reorder at one call and not another.

## How it fits the rest of the optimiser

- **Proved facts (ADR 0098).** A relaxation is a fact like any other: it rests on the subsumption goal and the clone's goals, by id, and is kept only if they were proved without trusted premises. Under `--optimise-from=trusted`, the same rule as other facts applies. The trust report lists each relaxed call, and `.debug_pia_facts` records it next to the other facts (section 6).
- **Callee `ensures` across modules (#684).** A relaxed call's facts are the clone's. Across modules, a clone needs `a`'s body, so relaxation across a module boundary happens only where the verifier has it: a transparent export (ADR 0076, section 1), whose body is already in the interface hash, or `--whole-program` (section 6). LTO alone cannot relax, because it runs after contracts are erased.
- **Whole-program specialisation (#685, #802).** Probes for dead arms run in the clone as they run in any function, and a context clone gives them `b`'s facts, so arms that are reachable in `a` but not from `b` go. Specialising for constant arguments is the special case where `b`'s context fixes an argument.
- **Theories (ADR 0036).** What a relaxation may change is what the theories behind `b`'s contract cannot tell apart, so theories are where the room comes from: a stream theory makes write boundaries invisible, a multiset theory makes order invisible, a map's model makes its layout invisible. A new theory makes new relaxations possible without any change to the optimiser.
- **Fast math under `@fp` (ADR 0012, ADR 0038).** For floats, strict library kernels vectorise inside `@relax` callers without changing anyone else. It also refines #627, which codegen fixes today with a fence at every float crossing a call into or out of a licensed function ([codegen](codegen.md#arithmetic)). Inlining a licensed callee into a licensed caller and reassociating across the call is a relaxation of the callee's result to the order-free bound at that call. Where the caller's subsumption goal proves with that bound, the reassociation is sound and the fence can go; where it does not, the fence stays.
- **Modularity.** A caller's proof normally depends only on its callees' contracts (`modular` in `CallRule.lean`). A clone is a copy of `a`'s body, so `b`'s object now depends on that body too, as an inlined body does (`strongest_not_modular`). Within a module they are rebuilt together; across modules the body is in the interface hash already, for the same reason.
- **Cost bounds (ADR 0062).** A `costs` clause is part of `b`'s contract, so a relaxed `b` must still meet it, and a clone states its own. A relaxation that only makes code cheaper never breaks one, but the check is the subsumption goal like any other.

## Suggestions from anywhere, checked by an oracle

Dean asked (2026-12-03) whether the flow stays sound when the relaxations come from somewhere the compiler cannot trust, such as an LLM that proposes them, with an oracle that says whether each one is sound. It does, and the proof separates the two roles exactly.

- **The suggester is untrusted.** It proposes candidates, each a contract `D` and a clone body. It may be a heuristic, a search, a model, or an adversary. `oracle_sound` quantifies over every list of suggestions, so nothing it proposes can make the result wrong. It can only make it slower or faster.
- **The oracle must be sound and need not be complete.** It answers yes or no for a candidate, and yes must mean that the subsumption goal and the clone's goals hold. It may say no to a good candidate, or run out of time, and that costs only the optimisation: the pipeline falls back to calling `a` (`identity_relaxes`). In Pia the oracle is the verifier. A suggester may also bring its own proof, a Lean proof or a lemma for Z3, and then the oracle is the checker of that proof, as `by lean` lemmas are checked today (ADR 0061).
- **An unchecked oracle breaks it.** An oracle that accepts whatever it is shown, such as a model asked "is this relaxation fine?" with nothing checking its answer, lets through a clone that returns -1 under `ensures result >= 0` (`unsound_oracle_breaks`). So a model may propose but never decide.

[ADR 0108](adr/0108-relaxation-hints-from-a-tool-written-in-pia.md) proposes how: a separate tool, `pia-relax`, written in Pia, asks a backend (a model or a search) for candidates and writes the ones piac proves and that improve a benchmark counter as hint files of Pia source, checked in next to their module. piac only checks hints, once per change, with the proof cache; it never runs a model, so builds stay deterministic. The same steps are a command, `pia relax`, and `:relax` commands in `pia mcp`, so an agent can generate the candidates itself and use the tool as its oracle, one step at a time. [ADR 0109](adr/0109-a-relaxation-model-trained-on-pia-and-run-by-pia.md) proposes a small model for the tool's `local` backend, trained on the verifier's verdicts from these runs and run by `Pia.Llm`.

`oracle_verified` shows the result is again a verified program whose contracts agree with the original everywhere but the new clone, so the pipeline can run edge after edge with a fresh suggester each time.

This answers the worry that relaxation search is hard. Searching for the best relaxation is hard in general: the demand may not be expressible as a contract or decidable, and with several calls there is no weakest choice (`no_weakest`). But soundness never rests on the search. Hard instances only mean the oracle says no, and the program keeps the code it had. The search can therefore be as speculative as tokens allow, which is the case for using a model for it: most real programs are in the tractable part, and the cases where the search fails cost an optimisation, never a proof.

Two views of a program's correctness meet here. A contract at the operation level says what may not happen: anything outside it is wrong. A contract at a boundary that matters, such as `b`'s, says what is enough: anything inside it is right. Relaxation widens the first towards the second, one call at a time, and at a single call the two meet exactly, since the weakest relaxation is the demand (`relax_iff_demand`). Across several calls they meet only as a choice of split.

## Is there always a relaxation path?

Dean asked (2026-12-03): given a subprogram with operation-level constraints `A`, and a higher-level constraint set `B` that is looser and closer to the domain, is there always a path of relaxations to the programs `B` allows, keeping the program correct at every step?

Yes, under four conditions, and the path can be one step long. Put the subprogram `b` behind a boundary function whose contract is `B`. Relaxing the boundary's one call to `b`, with `D = B`, reaches every implementation that is proved to meet `B`, whatever its structure (`boundary_complete`). Every program reached that way meets `B` (`relax_sound`). So the programs relaxation can reach are exactly the programs proved to meet `B`, and none outside it. That is the sense in which the space the narrow constraints allow and the space the wide one allows meet: at the boundary they are the same set. If `A` refines `B`, which is what "`B` subsumes `A`" means, the original program is in that set too, so the path starts where the program already is (`identity_relaxes`).

The four conditions are where the claim stops:

1. **`B` is about one run.** A property that compares runs, such as constant time, noninterference or bit-for-bit reproducibility, is not preserved by moving to any implementation that meets a weaker contract.
2. **Each step terminates.** A clone must be proved total, or the path can end in a program that meets `B` by never returning (`partial_clone_diverges`).
3. **"Proved", not "true".** The path reaches implementations with a proof. An implementation that meets `B` but whose proof the verifier cannot find, because the loop invariant it needs cannot be written or the goal is undecidable, is reachable in principle and not in practice. In the Lean model every true property has a proof, by inlining the callees (`strongest_complete` in `CallRule.lean`). In Pia that depends on what contracts can say and what Z3 and Lean can decide.
4. **The cheap path is the gradual one, and it is narrower.** The one-step path at the boundary needs a whole new implementation of `b`. Relaxing one call at a time from the leaves up, the progressive form, only changes the callees and keeps `b`'s structure, so it reaches the programs with that structure. And it has no unique best route, since the calls share `B`'s slack (`no_weakest`).

So the hypothesis holds as an existence result: there is always a correctness-preserving path, and the reachable space is exactly the valid one. What is hard is finding a good point in it, which is search, not soundness. That is where an untrusted suggester checked by an oracle fits.

## The idiom: state the intent at the boundary

Relaxation needs a gap between what a boundary promises and what its callees do. A function whose contract restates its body has none: `B` equals `A`, and there is nothing to relax. A DSL built from Pia metaprograms always has a boundary, the function each construct expands to, with the operation-level constraints in the code below it. Whether that boundary is useful depends on what its contract says.

So the idiom (ADR 0107, section 8; Dean chose an idiom with lints over a rule) is to state, at a boundary of meaning, what callers rely on and not how it is computed. A query states that its result is the same multiset of rows, not the same list in the same order. A numeric kernel states a tolerance against a real-valued spec, not the bits of one summation order. A container's `get` states the model fact `holds m k v`, not the probe sequence. A protocol handler states what the stream holds when it returns, not the writes and flushes that put it there. A metaprogram that generates such a function generates that contract with it, and generates `@relax` where the construct's meaning allows several results.

Two lints, designed with the ADR and computed from the candidates relaxation already tries, point at what the idiom would gain: `relax_candidate` at a caller whose call could be relaxed if it opted in with `@relax`, and `exact_contract` at a callee whose exact `ensures` no caller needs.

## Where it goes further

Demand composes. If `b`'s callers need less than `b`'s contract, `b` can be relaxed at each of them, and the clones of `a` inside it relaxed further against the smaller demand. Applied from the roots of the call graph down, a whole program is relaxed to what its roots promise. The roots are fixed: `main`, whose trace is its I/O and must stay exactly as written, and every exported function and module-level value, whose contracts are their ABI. `relax_verified` gives a verified program each time, so the order is free; a top-down pass over the call graph's cycles, roots first, is the natural one.

## Not in scope

- Weakening a contract a caller can see. `b`'s interface, contract and ABI never change, and neither do `a`'s.
- Relaxing anything a proof did not establish. A trusted `extern`'s contract is not a demand anything can be relaxed against.
- Choosing the error split across calls by optimisation. The first split that proves, in program order, is the one used.

## Open questions

1. Whether a functional caller should be recognised only from the syntactic form `ensures result = e`, or by a goal asking whether two results can differ. The syntactic form is cheap and covers the cases seen so far.
2. The order among several alternatives declared for the same callee, by its library and by a DSL built on it. Declaration order within a module is deterministic; across modules it needs a rule, which the first DSL that declares alternatives will show.
