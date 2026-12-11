# Verifier v0

Status: implemented in M5 ([#6](https://github.com/pia-language/pia-lang/issues/6)).

`piac --verify file.pia` lowers a program ([irgen.md](irgen.md)) and tries to prove every goal in it. It prints one line per goal and a summary, and exits with status 1 if any goal fails, or is skipped without `--allow-unproved` accepting it (the same flag as codegen, [codegen.md](codegen.md)):

```
overflow.pia:18:36: failed: '+' does not overflow u8
  counterexample: a = 248, b = 248, result = 496
overflow.pia:23:38: proved: '+' does not overflow u16 [intervals]
3 proved, 2 failed, 0 skipped
```

`piac --verify --emit=mlir` prints the IR as well, with the report on stderr. Every op whose goals all hold carries `pia.proved = "intervals"` or `pia.proved = "smt"`. `piac --dump-smt` prints each solver query.

This follows the pipeline in [architecture.md](architecture.md#verifier). The limits of v0 are listed at the end.

## Goals

The verifier walks each function in order and collects these goals:

| Goal | Raised by |
| --- | --- |
| `nooverflow` | `pia.add`, `sub`, `mul`, `div`, `band`, `bor`, `bxor`, `shl`, `shr` and narrowing `pia.convert` in `overflow(proof)` mode, which is the default. Also `pia.to_index` on a signed type (the index is not negative) and `pia.from_index` to a type narrower than `usize`. |
| `nonzero` | the divisor of `pia.div` and `pia.rem`, in every mode |
| `shift` | the amount of `pia.shl` and `pia.shr` lies in [0, w), w the storage width of the shifted value's type, in every mode |
| `inbounds` | `pia.load` and `pia.store`: `0 <= i < len`. `pia.slice`: `0 <= lo <= hi <= len` |
| `assert` | `assert p`, and `pia.abort`, whose claim is `false`: the path to it is impossible |
| `ensures` | each postcondition, at the return |
| `requires` | each of the callee's preconditions, at a call |
| `invariant` | each loop invariant, on entry and after each iteration ([Loops](#loops)) |
| `decreases` | each loop measure, and the function's measure at each recursive call ([Termination](#termination)) |
| `nonzero` | the step of a `for` loop, when it is not a constant |
| `emptyslot` | a `pia.store` marked `pia.fills`, which stores a box or other owning element: the element written over owns nothing ([ADR 0048](adr/0048-buffers-whose-elements-hold-slices.md), section 6); for a linear element with no slices, the slot it fills was moved out of, and for one marked `pia.moved_out`, the element is in its slot (#1227) |

`wrap`, `saturate` and `trap` arithmetic raises no overflow goal. Wrapping and saturating results are modelled exactly. A trapping result is the exact value, since the program stops if it does not fit. A contract's arithmetic is exact mathematics whatever the function's mode, so in an `@overflow(wrap)` function `ensures result = a * b` means the true product; IRGen gives it the `proof` mode unless the contract states a mode itself. Code keeps its mode wherever its value goes: `let x = a +| b in assert (int x = int a + int b)` fails, as does a cost counter's saturating add read as if it did not saturate. A wrapping op the compiler makes where facts keep it exact, such as a collective's `hi - lo` under `lo <= hi`, is read exactly where only contracts read it, as before (tests/verify/overflow_in_asserts.pia, [#1235](https://github.com/pia-language/pia-lang/issues/1235)).

**Specifications are exact.** Ops that only feed contracts, such as the arithmetic in `ensures 2 * result <= a + b`, compute mathematical values and raise no goals. A contract can mention `a + b` without it overflowing, and `len xs > 0 ==> xs.[0] < 10` can read `xs.[0]` under its guard. An integer literal takes the type of the value beside it when it fits that type, and is an exact `int` when it does not, so `result * result <= 65025` with a `u8` result, or a literal past 128 bits such as `340282366920938463463374607431768211456 * result`, means what it says ([contract_large_literals](../tests/verify/contract_large_literals.pia)).

Goals are kept in the verifier's own list, in walk order. The architecture describes materialising them as `pia_contract.obligation` ops, and that waits for the modular and incremental work, where obligations must outlive one run. The verifier already accepts `obligation` ops, and `nonzero` was added to the obligation kinds.

## Intervals first

Before calling the solver, the verifier tries the operand ranges. A value's range is its type, narrowed through widening conversions, constants and other proof-mode arithmetic: `a * b + c` on `u8`, `u8` and `u16` lies within `[0, 130560]`, so it fits in `u32`. These goals are proved by intervals:

- arithmetic whose exact range fits the result type
- a divisor whose range excludes zero
- a quotient of non-negative operands, which lies in `[0, a]`
- an index into a fixed array whose range lies within the array, such as `lut.[i]` with `i : int{0..255}` and a 256-element `lut` ([design.md](design.md#primitive-types-and-overflow))

Everything else goes to the Presburger stage, then Z3.

## Presburger

A goal the intervals leave is next given to MLIR's Fast Presburger Library (FPL), which decides linear integer arithmetic exactly ([ADR 0020](adr/0020-presburger-for-affine-goals.md)). Bounds of affine subscripts such as `xs.[2 * i + 1]`, whether two views of a buffer overlap (the goal that makes them `noalias`), and whether a `spread` iteration owns the cell it touches are all questions about integer points cut out by linear constraints, and FPL settles them with no solver and no timeout.

The stage reads the goal's query in the `smt` dialect, before it is exported for Z3 (below), as a formula over integers. A bit-vector is its signed value, and a sum, a difference or a product with a constant that could wrap gets a variable for the wrap-around, `t = e - 2^w k`, so the translation is exact: FPL never proves what the bit-vector semantics does not. Division and remainder by a positive constant of a value known to be non-negative become a quotient and a remainder. Anything else, such as a buffer's element, a spec function's value, a quantifier or a product of two variables, becomes a fresh variable that can be any value of its sort. That only weakens the query, so an empty set is still a proof. Only the assertions that share a variable with the goal, directly or through others, are read, and a term the encoder built again in another assertion is the same variable.

The formula is put in disjunctive normal form, and FPL searches it depth first on one simplex tableau: each assertion with a choice of disjuncts (an implication from a path condition, say) is a branch, a branch whose rational relaxation is empty is cut, and an assertion the path already implies is skipped. The goal is proved when every branch is cut. A disjunct that a fact already on the path refutes on its face, `x <= 7` where the path says `x >= 8`, is dropped without a check, and an assertion left with one disjunct is taken without branching: so the facts a function's calls ensure under `if c then ... else`, each read as `c or ...`, cost no checks where the goal is in the `else` (tests/verify/presburger.pia, [#1070](https://github.com/pia-language/pia-lang/issues/1070)). Integer emptiness, which can be slow over 64-bit ranges, is asked only of small polyhedra with small coefficients; otherwise a branch that survives sends the goal on to Z3, which decides it as before and gives the counterexample. So does a goal that needs more than 160 variables. A goal whose search stops at 64 emptiness checks or at a leaf with a point, and whose problem holds a clamp (below), has its translated problem handed to Z3's linear integer arithmetic, with a budget of 1,000,000: the problem only weakens the query, so unsat there proves the goal, which is still reported `[presburger]` and costs what Z3 spent. A cost bound summed over several calls is such a goal: each counter saturates, so the sum is clamped at every call. The translation reads a clamp whose range cannot reach the bound as the sum itself, and bounds one that can by both of its sides, `t <= x` and `t <= hi`, as facts that need no branch; a choice between two terms, `ite`, lies within the hull of their ranges. Bit-blasting those 132-bit sums timed out through a `Freeing` allocator, and Z3 decides the stage's problem in milliseconds (tests/verify/cost_sums.pia, [#1043](https://github.com/pia-language/pia-lang/issues/1043)). The translation runs as each goal's query is built, and the search on the solver threads (`--jobs`), before Z3. With `--proof-cache`, a goal FPL proved is stored like one Z3 proved, its entry marked `by presburger`, and a goal the cache already answers is neither translated nor searched again. The key says whether the goal is offered to the stage: a query can be asked both ways, as a spec function's goal asked again under its guards is, and with `--no-presburger`, so each way keeps its own entry and a cached goal reports the stage that proves it without the cache ([#1189](https://github.com/pia-language/pia-lang/issues/1189), tests/verify/proof_cache_stages.pia).

When Z3 finds a model of the stage's problem instead, the goal is most likely false, and the model is where to look for its counterexample ([#1120](https://github.com/pia-language/pia-lang/issues/1120)). Z3 is asked for the model nearest 0, so the counterexample is one a reader can follow. The problem only weakens the query, so the model is a lead, not yet a counterexample: its values are pinned on the declared constants of the goal's query, and Z3's int-blasting decides it, with a budget of 2,000,000. Int-blasting is exact both ways ([ADR 0066](adr/0066-int-blasting-for-nonlinear-goals.md)), so its model is a counterexample, found in seconds where bit-blasting the 132-bit sums ran out of time. A query with quantifiers is bit-blasted instead, since int-blasting can stall on one where no budget stops it, and with the constants pinned the bit-blaster mostly propagates them. When the attempt finds no model, the goal goes on to Z3 as before. A goal that uses a theory gets its counterexample from the query with every axiom (below), but Z3 cannot give one there for a theory whose models are all infinite, such as `Pia.Mem.Blocks`, and searches until the timeout. So that query is given an attempt at a proof by instantiation alone, with a budget of 5,000,000, which proves the goal if it can; otherwise the goal fails with the counterexample that meets the axioms it uses, and the hint says so (tests/verify/cost_counterexample.pia):

```
cost_counterexample.pia:51:3: failed: the cost on calls is within its bound
  counterexample: h = any, m = 0, n = 0
  hint: the counterexample meets the axioms this goal uses; with every axiom of its theories, the solver found no proof and no counterexample (ADR 0036)
```

A goal FPL proves is reported `[presburger]`, marked `pia.proved = "presburger"`, and listed as the `presburger` engine in the certificate ([advisories](advisories.md)). `--verify-stats` counts these goals as `presburger=`, and they cost no Z3 resources. `--no-presburger` sends them to Z3 again, to compare. `--presburger-check` has Z3 solve every goal FPL proves as well, and fails one that Z3 refutes, so the two decision procedures are checked against each other; the test suite runs with it (`tests/verify/presburger.pia`).

## Encoding

Each remaining goal becomes one query in the upstream `smt` dialect. The query is exported to SMT-LIB and decided by Z3 in-process ([ADR 0011](adr/0011-mlir-and-z3-implementation.md)). It holds:

- every parameter as a constant, with its type's range assumed
- the function's ops up to the goal, as terms
- every earlier goal as an assumption, which is sound because each is checked in its own query
- the goal's negation under the path condition

`unsat` means the goal holds. With `sat`, the model is the counterexample.

**Integers are bit-vectors.** Every Pia integer is a signed bit-vector of one width per function: 68 bits, wide enough for the exact sum or difference of any values in `[-2^63, 2^64 - 1]`. A multiplication widens a function to 132 bits only when its exact product can need more than 66 bits, which the operands' types decide: `u8 * u8` or `77 * r` stays at 68, `u64 * u64` or a product of `usize` values does not. The function's callees count too, since their contracts are encoded at each call. So one wide product slows only the functions that compute it, and the encoding never wraps by accident. Ranges are constraints on these bit-vectors. `wrap` reduces into the type with `bvsmod`, and `saturate` clamps with `ite`. `index` uses the same sort.

**Booleans** are SMT booleans. In contracts `&&`, `||` and `==>` are already plain logic. In code they arrive as `scf.if`, which becomes `ite`.

**Arrays and slices** are SMT arrays from index to element. A fixed array's length is its type's. A slice's length is a constant in `[0, 2^64 - 1]`. `pia.store` produces a new array term. After an `if`, the two branches' arrays merge with `ite`. A constant array (`pia.const_array`) is a broadcast array with each value stored into it, so every element is known. A `with_arena`'s region (`pia.region`) is a new broadcast array of zeros each time it is reached. A slice `pia.slice` has no array of its own: the verifier tracks its length and its offset in the root buffer, and reads and writes it there. A callee sees a slice argument as a fresh array, linked to the root by `forall i. 0 <= i < len ==> v[i] = root[off + i]`. A callee that writes it leaves a fresh root that equals the old one outside `[off, off + len)`. Every loaded element is assumed to lie in its element type's range.

**Control flow.** The two branches of `scf.if` are walked under the condition and its negation, and the results merge with `ite`.

**Atomics** ([ADR 0052](adr/0052-atomics.md), section 3). Another task may write a cell between any two accesses, so the verifier models nothing of the cell itself. Each `atomic_load`, and the old value each read-modify-write or `atomic_cas` returns, is a fresh value of the cell's type with its range assumed, so two loads of one cell may differ. `atomic_cas` succeeded exactly when its old value equals `expected`, which needs no extra fact, since that is the comparison the program makes. Stores and `desired` meet the cell's type through IRGen's conversion, which is a goal on a refined cell, so a refined cell's range holds across every task, one store at a time. An `@proof` add on a refined cell is the goal that the old value plus the operand stays in the range, for an old value about which only the range is known. A function with an atomic op never defines a value, so its callers use its contract, never its body.

**Records** are replaced with their fields before encoding ([irgen.md](irgen.md#records)). So a `pixel` parameter is four constants, and its counterexample values are named `p.r`, `p.g`, `p.b` and `p.a`.

**Buffers of slices** ([ADR 0048](adr/0048-buffers-whose-elements-hold-slices.md)) are an array of arrays with an array of their lengths. `xs.[i]` is element `i`'s array and length; a write through it goes back into `xs`, and every other slice read from `xs` is read again from it, so two reads of one element agree. Distinct elements are distinct arrays, which is sound because only elements that own their slices can be written through. A callee that may write such a buffer leaves its contents and lengths unknown. A callee's contract and a spec function see the elements' lengths too: a spec function over a buffer of slices takes them as one more argument, so calls with different lengths are different applications, and `old` reads them as they were on entry. An `if` that replaces an element in one branch merges the lengths as it merges the contents (tests/verify/vec_boxes.pia). An element moved out (`pia.moved_out`) gets length zero and keeps its contents, which the moved value reads, so the element left behind owns nothing and every access through it is out of bounds. A store marked `pia.fills` is a goal, "the element written over owns nothing": the old element's length is zero. An `out` buffer of slices, whether a parameter or what a function marked `pia.out_result` lends, starts with every length zero. So does a local fixed array of them (`pia.region`), such as `[m]` for a record `m` holding slices, until its elements are written, and a copy into one keeps the lengths with the contents (#1214, tests/verify/slice_buffer_lengths.pia).

**Slots of linear elements** (#1227). A buffer whose elements are `@linear` or have a drop, and hold no slices, keeps which slots are full in the same place, one entry per element: 1 for a full slot, 0 for one moved out of. A read as a value, marked `pia.moved_out`, is the goal "the element is in its slot" and leaves 0; a store marked `pia.fills` is the goal "the slot it fills was moved out of" and leaves 1. `moved s.[i]` in a contract, `pia.moved`, is whether the entry is 0. The state is made when something first asks for it: a parameter's on entry is unknown unless its contract says, an `out` buffer's slots start empty, and a buffer written since entry is unknown. It merges across `if` like the lengths, follows a buffer an `if` yields, and reaches a callee whose contract tests `moved` of that parameter, which then says what the call leaves (tests/verify/linear_slots.pia).

**Calls** use the callee's contract, not its body. Its preconditions become goals, with the arguments substituted. The result is a fresh value of the result type. The callee's postconditions are assumed about it, with `old` reading the arguments as they were before the call. A call under `old`, as in `ensures held m = old (held m)`, is the call the walk made with the parameters' entry values, so it means what the callee's contract says; this holds for a parameter holding a buffer too, when the callee's postconditions read no buffer's elements (tests/verify/old_calls.pia). A function with a spec-only result whose body only computes on its parameters, such as `held (m : bump) : Alloc.heap = m.h`, is unfolded at its callers like a pure function of scalars. A callee that returns one of its parameters unchanged gives a result equal to that argument. Repeated calls of a pure function — one in the module that writes no parameters and performs no atomic, foreign or unsafe operations — are bound to one uninterpreted function per result field, so mentioning a call several times in a contract (or across code and a contract) refers to the same value (tests/verify/pure_contract_calls.pia). Buffers the callee may write (`out` or `inout`) are fresh arrays afterwards. Recursion needs nothing special.

**What the rule guarantees** is proved in Lean, in [tests/lean/CallRule.lean](../tests/lean/CallRule.lean) (checked by `//tests/lean:call_rule_test`). For code that runs, the rule is sound with no termination argument: every run that returns meets its contract. For a call that never runs, a lemma call or a call in a contract, it is sound only because each callee terminates, which is why a call within a cycle of the call graph is a termination goal ([Termination](#termination)). A caller's proof holds for every implementation of its callees that is verified against their contracts, and a weaker precondition with a stronger postcondition keeps it, which is what separate builds and the certificate check rely on. What the rule gives up is precision: a contract weaker than its body proves less than the body would. Within a module, a pure function of scalars is unfolded at its callers ("Pure functions of scalars" below), but an importer sees only its contract, so the same call can prove in its own module and fail in another. [ADR 0076](adr/0076-transparent-exports.md) (Proposed) exports such bodies so that a module boundary never changes what proves.

**`old e`** reads the function's arrays as they were on entry.

**Quantifiers.** `forall (i in lo..hi). p` becomes an SMT `forall` over the bound variable, `(type range && lo <= i && i < hi) ==> p`. `exists` conjoins the guard instead. A `forall` that is the goal also assumes that each element its body reads is in its type's range, as a load in code is (none for an element it only tests for equality, and only `0 <=` for an unsigned element it only compares, since the upper bound made some goals time out): `forall (k in 0..n). 0 <= pos.[k]` holds for a `[usize]`, whichever side of the comparison the element is on (#330, tests/verify/quantified_loads.pia). An assumed `forall` keeps the plain guard, since with those hypotheses it would say nothing about an element whose range the query never states, and so does an invariant's goal after an iteration, as its loads outside quantifiers do (below), except for each element it passes to a call: a callee's postcondition quantifies over its parameter's type, as a frame `forall (x : usize). p a x = old (p a x)` does, and says nothing of an element out of that range, so the goal assumes that element's range (#1111, tests/verify/invariant_call_frame.pia).

**Division.** Z3 bit-blasts division, and cannot show `a mod b < b` on 68-bit values, or `(a / b) * b + a mod b = a` on 32-bit ones, within its timeout. So beside each division the encoding states, when `b` is not zero, the facts of truncating division: `(a / b) * b + a mod b = a`; the remainder has the dividend's sign and `-|b| < a mod b < |b|`; the quotient lies between zero and `a` (or `-a`), is `a` or `-a` when `b` is 1 or -1, and is strictly inside when `|b| >= 2`; and for non-negative operands `0 <= a / b <= a` and `0 <= a mod b < b`. Inside a quantifier, where the operands may be bound variables, it does not. A goal whose query divides by a value that is not a constant is first tried with `bvsdiv`, `bvsrem` and `bvmul` as uninterpreted functions, in a Z3 context of its own and with a small budget (500,000 rlimit units): any function models an uninterpreted one, so unsat there is a proof, and goals that follow from the facts alone, such as a quotient fitting its type, are proved without bit-blasting a divider. Otherwise the exact query decides, and gives the counterexample. Bit-blasted dividers are also what makes a goal's cost vary between runs on different numbers of threads, so this keeps proof cost reproducible ([ADR 0032](adr/0032-parallel-sliced-cached-proving.md)).

**Products.** Bit-blasting is exact, but a 68- or 132-bit multiplier is a large circuit, and goals such as `a <= b ==> a * c <= b * c`, or a pixel index `(y * w + x) * c + k < w * h * c`, time out on it. So a quantifier-free nonlinear goal, one whose query multiplies two non-constant terms or divides by one, is next tried with Z3's int-blasting solver ([ADR 0066](adr/0066-int-blasting-for-nonlinear-goals.md)). That solver is `(then ackermannize_bv smt)` with `smt.bv.solver = 2`, which reduces ground uninterpreted function applications and decides the bit-vector query as integer arithmetic. It runs in a context of its own, with a budget of 5,000,000 rlimit units. The translation is exact, so unsat is a proof, and on anything else the bit-blaster decides and gives the counterexample. Goals with a `@solver` strategy, theory axioms, `assume`s or quantifiers keep the bit-blaster. A goal that converts a machine integer to `int` or `real` (`bv2int`) takes this path too, even when it is linear, if it is quantifier-free and either compares floats' real values or uses no reals at all: bit-blasting decides `int a + int b = int c` on two `u32`s only by blasting the conversion, which did not finish in two minutes, and int-blasting proves it at once. Pia.Math's `f64` square root, whose contract squares 53-bit significands over unbounded integers, depends on it. `--verify-stats` counts the goals proved this way as `intblast=`, and `--no-int-blast` turns the attempt off.

**Buffers of slices.** A record that holds a buffer of slices, such as `Pia.Mem.Nodes`'s directory of segment leases, is an array of arrays in the query, and a spec of the record is applied to every one of them. A frame carried across calls, such as `ensures forall (c : u32) (o : int). old (lent_k g c o) ==> lent_k g c o` on each of the store's mutators, then makes Z3 compare the record's arrays from call to call, and its extensionality axiom, that two arrays with the same elements are equal, was instantiated tens of thousands of times until it ran out of time, though no proof needed it (#1135). So a goal whose query holds an array of arrays is next tried without that axiom (`smt.array.extensional=false`), in a context of its own, with a budget of 4,000,000 rlimit units. A solver with fewer facts proves less, never more, so unsat is a proof; on anything else the full query decides and gives the counterexample. `Pia.Mem.Nodes`'s `pick`, which carries those frames through two loops and five helpers' calls, proves this way in under a second and timed out with the axiom; 577 of the module's 580 goals over buffers of slices prove without it. `tests/std/nodes_lent.pia` holds a lease from `take_keys` across `take_ids`, `store`, `remove` and `set_value`.

**Timeouts.** Each obligation is one Z3 query with two limits. The one that decides is `--solver-rlimit=<n>`, Z3's deterministic resource count, which does not depend on load or on the machine's speed; piac defaults to 1,200,000,000. `--solver-timeout=<ms>` is a wall-clock safety net, 600 seconds by default. A wall-clock limit alone would depend on load: a goal that proves in 5 seconds alone can time out while other goals and builds share the cores, and that is the normal case now that goals are solved in parallel. (`pia repl` and `pia-lsp` still use a wall-clock limit, `--timeout-ms`, since they answer interactively.) `--solver-cost` verifies like `--verify` and prints each proved SMT goal's resource count, as `(cost N)`, so a limit can be chosen from measurements. `--goal-times` prints how long each proved goal took to solve, as `(N ms)`. A slow proof can be cheap: its time may go into encoding the queries, not solving them, which the sum of these times shows. A goal the solver gives up on is reported as failed, with the reason, such as `[the solver gave up: timeout]` or `[the solver gave up: max. resource limit exceeded]`. The `pia_object` Bazel rule passes `--solver-rlimit=1200000000`, about 20 times the costliest goal in the repository (`settle` in docs/streams.pia.md, 56,923,063), and a 600-second timeout that serves only as a safety net, so whether a build proves its goals does not depend on load.

**Counterexamples** name the parameters, using the names IRGen records in the block arguments' locations, and slice lengths as `len xs`. They add the values that explain the goal: `result` for an overflow, `index` and `length` for bounds. Array contents are not shown yet.

A goal that is a `forall`, or holds one where it is not negated, as in `ensures` or a `match` arm, names its witness ([#1264](https://github.com/pia-language/pia-lang/issues/1264)). The negated goal is an `exists`, so beside the goal's query the encoding makes a lead query, in which the quantifier is its body at a constant of its own, as Z3 skolemizes it anyway, and each call in the body that reads the constant is named by its source text. The lead query is solved only once the goal has failed, with a budget of 5,000,000, so a proof's query and its cost are what they were; its model gives the counterexample, which shows the constant under the bound variable's name, then each of those calls with its value there, first. If the lead query finds no model within its budget, the goal's own counterexample is shown. In a query with more than 16 fields, a field that no assertion relates to anything but through an uninterpreted function explains nothing, so it is counted rather than listed; an assertion about the field alone, such as its range, does not count, and the goal's own assertion shows every field it names: a container's specs, `valid s` and `holds s z`, take every field of every allocator, and a postcondition over three B+ tree sets once listed about 40,000 characters of zeros and fresh ids without the key that breaks it. Written with `a | b` where `a & b` was meant, its failure now reads:

```
f.pia:25:3: failed: the postcondition holds
  counterexample: z = 0, holds s z = true, holds (old s) z = false, holds a z = true, holds b z = false, and 825 fields only opaque functions read
  hint: 'Pia.Mem.BtreeMap.holds#2' is opaque here; 'with Pia.Mem.BtreeMap.holds#2' may prove it (ADR 0063)
```

The key 0 is in `a` and not in `b`, and `extend` put it in `s`. `tests/verify/quantifier_witness.pia` has a smaller one, and nested quantifiers, `forall (i : u16) (j : u16)`, name both variables.

## Parallel, sliced and cached proving

Build time is a benchmark ([ADR 0032](adr/0032-parallel-sliced-cached-proving.md)). Goals are listed in walk order on one thread. Their SMT queries are then encoded on a pool of threads, one per core unless `--jobs=N` says otherwise, each goal in a scratch module of its own, and decided on such a pool, each in its own Z3 context. A query is the same text on any number of threads, so the proof cache keys do not change. The report keeps the walk order, and under an rlimit every goal has the same result on any number of threads.

**Slicing** cuts a query to the goal's cone of influence: the negated goal, and every assertion that shares a symbol with one already kept, transitively. A precondition about `b` stays out of a goal about `x`. An `unsat` slice proves the goal, since only hypotheses were dropped. Otherwise the whole query is solved again, so slicing never stops a goal from proving, and a counterexample always comes from the full query. By default it is automatic, and only in a function with a buffer of records, which ScalarizeRecords marks `{pia.record_buffers}`. There, a goal is sliced when the slice drops a whole declaration, a symbol the goal cannot reach: one buffer per field means a goal about `xs.[3].a` is asked alongside quantified facts about `xs.g` and `xs.b` that it never needs. Those facts make Z3's search grow quickly with the number of fields. Copying four-field records through a view costs 777 million resource units in full and 1.6 million sliced. `--slice` slices every goal whose slice is smaller, and `--no-slice` always solves the full query. Elsewhere slicing costs more than it saves: applied to every query that drops a declaration, it raises the streams demo from 269 million resource units to 395 million, and forcing it with `--slice` gives 392 million and 47 seconds on one thread, against 269 million and 33 seconds without. Smaller queries are not always easier for Z3, and a goal whose slice is satisfiable is solved twice. With the rule limited to buffers of records, every file in the benchmark (tools/bench) costs what it did before. The benchmark keeps measuring it.

**Selecting goals.** `--verify-only=<spec>` proves only the goals the spec selects, and can be repeated; a goal is proved if any spec selects it. piac takes one input file, and a second is an error, so a selection that a shell passed with a space before it, as zsh passes an unquoted variable, is reported rather than verifying the whole module (#376):

```sh
piac --verify-only=settle streams.pia.md          # one function
piac --verify-only=streams.pia.md streams.pia.md  # one module
piac --verify-only=edges.pia:41 edges.pia         # the goals on one line
```

An overloaded function's name selects every overload, and `'sqrt(f64)'`, its name with its parameter types as the report prints it, selects one. A generic function's name selects the goals of its proof over its type parameters, which is checked once; a generic proof it calls but that is not selected is relied on by its contract, as an unselected function is (`tests/verify/verify_only_generic.pia`). Earlier goals are still assumed, as in a full run. Unselected goals are left out of the report, and a selective run never generates code.

**Opaque arrays.** An array that a query only passes to spec functions, never reading, writing or comparing it but with `=` to another such array, is solved as a value of an uninterpreted sort, in every place it can be one. That is the state of a lower layer, such as a map's allocators, which the caller's goals reason about only through the map's specs. To give a model, Z3 must decide for each pair of array terms whether they are equal, and the pairs grow with the square of the arrays: a goal that did not hold, after a few calls on a hash map over three heaps (84 arrays each), gave up at 5 GB and more, where the opaque values give the counterexample in about a second ([#1006](https://github.com/pia-language/pia-lang/issues/1006), [#1092](https://github.com/pia-language/pia-lang/issues/1092); `tests/std/hash_map_false_goal.pia`). Each array sort has at least 2^256 values, more than any model of the opaque sort uses, so the two queries are satisfiable together: a proof of one is a proof of the other. It applies from 32 such arrays up, and not to queries with theory axioms: a few arrays cost Z3 few pairs, and a generic B+ tree goal over eleven of them proved only as arrays. `--verify-stats` counts the queries it changed as `opaque`.

**Proof cache.** `--proof-cache=<dir>` keeps a file per proved goal, named by the SHA-256 of the Z3 version, the solver signature, the rlimit and the query. The solver signature is the SHA-256 of `pia-solve`, the binary built from the solving code alone (`src/verify/Solve.cpp`, Z3 and the Presburger stage; [ADR 0115](adr/0115-proofs-keyed-by-their-queries.md)), compiled into piac, which prints it with `piac --solver-signature`: a change to how goals are solved, such as the strategy ladder or slicing, starts a fresh cache, and a change elsewhere in the compiler keeps it. A goal whose query is unchanged is not solved again, and calls are encoded from contracts, so editing a callee's body does not invalidate its callers. Failures are never cached. If an [advisory](advisories.md) revokes piac's Z3, every entry piac could read was made by that Z3, so it warns and neither reads nor writes the cache.

**Goal files.** `piac --emit=goals -o <dir> f.pia` proves the file as `--verify` does, but writes each goal that needs Z3 to `<dir>` as a goal file instead of solving it, and reports it as `skipped: ... [encoded to <hash>.goal]`. A goal file holds exactly what deciding the goal reads: its queries as SMT-LIB, what the Presburger stage made of them, the strategy, the rlimit and the options that change a verdict, but no source locations, so a compiler change that leaves the queries alone leaves the files byte-identical. Each is named by the SHA-256 of its bytes, and the files are the same on any number of `--jobs`. `pia-solve -o <out> <dir>` (or `piac --solve`, the same code) decides them on `--jobs=N` threads and writes `<hash>.verdict` for each, recording the solver signature. A goal stopped by `--solver-timeout` rather than the rlimit has no verdict that another machine would repeat, so it gets none and the run fails ([ADR 0115](adr/0115-proofs-keyed-by-their-queries.md), step 3). The proof cache is not read with `--emit=goals`: the goal files are what gets cached.

**Statistics.** `--verify-stats` prints one line to stderr, here for `docs/streams.pia.md` on one thread:

```
verify-stats: goals=243 unselected=0 intervals=21 skipped=0 solved=222 cached=0 sliced=0 unsliced=0 threads=1 cost=269094119 encode_ms=947 solve_ms=30213 ...
```

`solved` counts the queries sent to Z3, `cached` the goals the cache answered, `sliced` the queries slicing made smaller, `unsliced` the slices solved again in full, `intblast` the nonlinear goals Z3's int-blasting solver proved (`--no-int-blast` turns it off), `presburger` the goals FPL proved without Z3 (`--no-presburger` turns it off), and `cost` Z3's resource count over every query. The rest of the line splits the goals by where they came from ([ADR 0037](adr/0037-idiomatic-pia-and-lints.md)): `type`, `type_smt` and `type_cost` for goals the types of values raise (overflow and narrowing, bounds, divisors, shifts, exhaustiveness, out parameters), and `contract`, `contract_smt` and `contract_cost` for written ones (preconditions at calls, postconditions, invariants, measures, assertions, laws), with how many of each needed the solver and what they cost. The line ends with `clauses`, the clauses Z3 made over every query ([ADR 0113](adr/0113-count-the-clauses-z3-makes.md)), then `cached_cost` and `cached_clauses`: what the goals the proof cache answered cost when they were solved, every query each took included, so `cost` plus `cached_cost` is what the run would have counted without the cache. Z3 bit-blasts a division or remainder lazily, during its search, and its resource count does not count that work, so a goal can take minutes at a low cost; the clauses it made count it. `--solver-cost` prints each goal's as `(clauses N)` after its cost, and the proof cache keeps them with the cost. After the report, a goal that cost a tenth of the rlimit or more, or for which Z3 made 20,000,000 clauses or more, gets a `costly_goal` warning ([Idiomatic Pia](idioms.md#decomposed-reasoning)). `tools/bench/proof_bench.py` runs these over the benchmark corpus on one thread and on every core, and CI fails when the cost or the clauses of any corpus file grow by more than 10%. On pull requests CI proves each file once, on every core, in three shards on Linux (`--passes=parallel`, `--shard=K/3`); the nightly run proves on one thread too. Z3's resource count varies by about 1% from run to run, since some of Z3's hash tables depend on memory addresses, so the benchmark compares reports exactly and costs within 5% over `tools/bench/baseline.json`. Pull request and merge queue shards restore a proof cache that main's runs wrote (`proof_bench.py --proof-cache`), so they solve only the goals whose queries changed and count the rest at the cost main recorded; the nightly run starts with an empty cache, solves everything and writes the cache afresh, and pull requests never write it.

## Loops

A loop is cut at its invariants, so the verifier never unrolls it.

```ocaml
let sum_to (n : u16) : u32 =
  let s : mutable u32 = 0 in
  for i in 0..n invariant s <= i * 65535 do s <- s + i done;
  s
```

1. **On entry**, each invariant is a goal, with the loop variable at its first value and the loop-carried values (`s` here) as they are before the loop.
2. **One arbitrary iteration** is then walked. The loop variable and the loop-carried values are fresh, and so is every buffer the loop writes. A `for` loop's variable satisfies `lo <= i < hi` and is a whole number of steps from `lo`. The invariant is assumed where it is written, so the goals in the body, such as `s + i` not overflowing, are proved for every iteration where it holds. At the end of the body, each invariant is a goal again, for the next value of the loop variable and the values the body leaves.
3. **After the loop**, what it computes and writes is fresh again, and only the invariant is assumed. A `for` loop's variable has then passed `hi` by less than one step, or equals `lo` if the loop never ran. A `while` loop's condition is also false.

An invariant's goal on entry knows that each element it reads outside a quantifier is in its type's range, as a load in code does, so `invariant xs.[0] >= 0` holds for a `[u32]` (`firsts` in `tests/verify/loops.pia`); after each iteration, the invariant assumed before it bounds them already. Later goals assume the invariant as written, so their queries are unchanged.

The iteration's assumptions hold under a fresh guard in the path condition, so they say nothing about the code after the loop. A loop without an invariant still works, but nothing is known about its loop-carried values in the body or afterwards: without its invariant, `s + i` above could overflow.

A `while` loop's invariant is written before `do` and holds each time the condition is evaluated. The condition's own goals, such as the bounds of `xs.[i]` in `while i < len xs && xs.[i] <> x`, are proved in the iteration, under the invariant.

## Termination

A `for` loop always ends. A `while` loop ends when it has a measure, `decreases m`, that is never negative and goes down on each iteration. That is a `decreases` goal at the end of the body, `m >= 0 && m' < m`, where `m'` is the measure after the iteration. A function's `decreases` is checked the same way at each call of the function by itself: `gcd b (a mod b)` with `decreases b` needs `b >= 0` and `a mod b < b`, under the path condition `b <> 0`.

A recursive call on a value of a recursive type needs no measure when it is structural: its first argument of a recursive type is a component of the parameter, as a name a `match` binds below the top is, or an element of a box or vec such a name holds ([recursive types](#recursive-types)). Its goal, "the recursion terminates: 't' is smaller in each recursive call", is that the argument's `depth` is smaller than the parameter's.

**Mutual recursion.** Functions that call each other, directly or through others, form a cycle, and each call within the cycle is a termination goal too. A call is taken on its callee's contract, so without one, two lemmas that each call the other would "prove" `ensures false`, and since codegen erases lemmas and calls in contracts, nothing would ever run them to find out. When every function in the cycle has a measure, the goal at a call from `f` to `g` is "the measure of 'g' at the call is below the measure of 'f'": `g`'s measure at the arguments is smaller than `f`'s on entry, and `f`'s is not negative. `is_even` and `is_odd`, each with `decreases n` and calling the other at `n - 1`, are proved. A cycle with a function that has no measure gets a `skipped` goal at each call within it, "'f' and 'g' call each other, and 'f' has no 'decreases' measure" (tests/verify/mutual_recursion.pia). A cycle never crosses modules, since an imported function is only its contract and imports form no cycles.

Any other `while` loop or recursive call with no measure gets a `skipped` goal ("the loop terminates", "the recursion terminates"). So `piac --verify` fails, and piac generates no code, unless `--allow-unproved` accepts it ([codegen.md](codegen.md)).

## Recursive types

A value of a `let rec` variant ([ADR 0047](adr/0047-recursive-sum-types-and-shared-references.md)) is a value of an SMT-LIB datatype: mutually recursive types and the types they hold are declared as one `declare-datatypes`, a generic one once per instance, and each constructor holds its payload's fields. A constructor, a `match` and its payload names are the datatype's constructor, tester and selectors, so the proof sees what a value was built from, as it does for a variant.

- **A buffer in a payload,** such as a `box`'s slot or a `vec`'s items, holds what it held when the value was built: since `box` and `vec` own their contents uniquely, the proof sees a recursive value as a value, not as a heap. That holds while only the value owns the buffer, so a function that writes a buffer after building a value with it, or writes a buffer taken out of a value, is not verified: each of its goals is unproved, with that reason. Z3 does not decide datatypes whose constructors hold arrays well, so the field is a handle, an element of an uninterpreted sort, and the array is a function of the handle.
- **`depth t` and `size t`** are spec-only `int`s, for `decreases` and other contracts. The verifier knows only that a depth is at least 0 and a size at least 1, and that a component's, including each element of a box or vec in the payload, is smaller than its holder's. That is what a measure needs; their exact values are not known.
- **Structural recursion** is a `decreases depth t` on the function's first parameter of a recursive type ([termination](#termination)).

A counterexample shows a recursive value as its constructor and its payload's fields in order, `Node {_, 7, 4294967295, _, 0}`, where `_` is a buffer (tests/verify/rec_types.pia, tests/verify/rec_aliasing.pia). Equality of recursive values, `@derive(eq)` and structural lemmas come with metaprograms over recursive types (step 4).

## Cost bounds

A function may bound what it spends on a counter with `costs c <= e`, after its other contracts ([ADR 0062](adr/0062-cost-bounds-in-contracts.md)). Every clause names its counter: `iterations` counts each iteration of a loop in the function, and `calls` each call of a function that is not a spec function or a lemma. A function has at most one clause per counter, and each is proved on its own. A function without a clause is generated and proved exactly as before.

```ocaml
let find (xs : [u32]) (v : u32) : usize
  ensures result <= len xs
  costs iterations <= len xs
  costs calls <= 0
=
  let i : mutable usize = 0 in
  while i < len xs && xs.[i] <> v
    invariant i <= len xs
    invariant spent iterations <= i && spent calls = 0
    decreases len xs - i
  do
    i <- i + 1
  done;
  i
```

**`spent c`** is what the function has spent on `c` so far: 0 on entry, one more at the start of each iteration's body, and at each call one more on `calls` plus the callee's own bound on each counter, with its parameters bound to the call's arguments. IRGen keeps it as a mutable local, so it is threaded through `if`s, `&&` and `||`, loops and `?` like any other, and a loop havocs it: an invariant has to bound it, as `spent iterations <= i` does above. `spent c` may appear in loop invariants, `assert`s and lemma calls, and only for a counter the function bounds. At the end of the body, which every `?` reaches as a branch, `spent c <= e` is a goal, "the cost on iterations is within its bound", reported with the contract goals at the clause. `e` is read at the parameters' entry values, so it takes no `old`.

**A callee's bound.** A callee with a clause for the counter contributes its bound at the call's arguments. A callee without one has a bound only if it has no loop and no recursion: the compiler adds up the calls its body makes, through any callees of its own, taking the larger branch of each `if`, and a C function (`= extern`) has 0. That bound is a constant, filled in once every function is made. Any other callee is an error at the call:

```
report.pia:15:3: error: 'wrapped' has no bound on iterations, so the cost of 'report' on iterations cannot be proved; add 'costs iterations <= ...' to 'wrapped', which calls 'total', which has a loop
```

A function with a clause that calls itself needs a `decreases` measure, since its own bound is then assumed at the call, as its `ensures` is.

**Function counters.** A counter may be a function of the module, `costs less <= e`: each call of `less` counts one, and a call of anything else adds that callee's bound on `less`. A callee without a clause has the bound 0 when it cannot call `less`: no path through its body, its callees' bodies, or a call through a function reference reaches `less`, and a function of another module or of C cannot name it. That holds whatever loops or recursion the callee has, so only code on the way to `less` needs a clause; the rest is inferred as for `calls`, counting each call of `less` (tests/verify/cost_functions.pia).

**Parameter and requirement counters.** A counter may also be a parameter of function type, `costs p <= e`, or a requirement of a concept that constrains the function's types, `costs less <= e` on a generic over `Ord t`. The function is proved once, over a stand-in for `p` or over `t`, and there each application of `p`, or call of the requirement, counts one; passing `p` on to another function adds that function's bound on its own parameter. A specialisation counts what `p` was given: a lambda by itself, a named function by its name, and a closure or a function object by `apply`, which counts every `apply` and so never undercounts. A lambda, a closure, or a caller's own function parameter passed on (its stand-in's `apply`) cannot be named by the body or call itself, so its specialisation is discharged by the proof over any argument. A named function or another object's `apply` may also be called elsewhere in the body, or call itself, so that specialisation is proved on its own, and a function that calls itself then needs its own bound. An instance of a generic counts calls of the `less` it is made at (tests/verify/cost_parameters.pia).

**Encoding.** A count is a `usize`, a bit-vector like every machine integer, and adding to it saturates at 2^64 - 1, which no run reaches, so a bound below that is exact and the additions raise no goal. It is not the `int` that ADR 0062 first described: Z3 relates an `int` to a loop's machine integers through `bv2int`, and the invariant `c = int i` of a loop that adds one to an `int` `c` timed out at 20 seconds, where `spent iterations <= i` proves in under 100 ms. `e` is an integer at its own types, converted to `usize`, so `n * m` on `u8` values keeps the function at 68 bits; an `int` bound is compared through `int spent`, which a caller cannot yet add to its own count. Codegen leaves the counter's arithmetic in place, with nothing reading it, and LLVM removes it, so `find` compiles to the same code with or without its clauses.

**Loops in a costed function.** Bounds multiply loop variables, as in `spent iterations <= i + i * m` for nested loops, and after the loop Z3 would bit-blast `exit * m` and `n * m` as two products it cannot tell are equal. So in a function with a cost clause, a `for` loop with a step of one also states `exit = hi` outright, unconditionally when the bounds' ranges say `lo <= hi`, as for `0..n`. A product of two `usize` values still widens the function to 132 bits and is slow to prove: nested loops over two slices need a lemma that does the multiplication, which is step 2's business with `Pia.Math.Log`.

**Logarithmic bounds.** `Pia.Math.Log` has `bits m`, the number of binary digits of `m` (`floor (log2 m) + 1`, and 0 for 0), with `log2` and `clog2`, over `usize` so a bound adds to a counter. They are defined by the count of leading zeros, so their laws are bit-vector facts: `bits_half m` says `bits (m / 2) + 1 = bits m`, and `bits_mono` that a smaller number has no more digits. `bits` is `@opaque`: a goal sees each call as a number of at most 64 and reasons with the lemmas, since unfolding the count of leading zeros at every call made Z3 bit-blast each one, and `with Pia.Math.Log.bits` reveals it where a constant needs it. A binary search states `costs less <= Pia.Math.Log.bits (len xs)` and keeps `spent less + bits (hi - lo) <= bits (len xs)` as its invariant. `Pia.Core.Algo.BinarySearch` calls a step lemma after each step, on the new range, so the lemma's ensures is the invariant's own term `bits (hi - lo)` and the goal is linear; a lemma about each branch's range would leave Z3 to show `bits` of the merged range equals one of them (tests/std/log_edges.pia, lib/Pia/Core/Algo/BinarySearch.pia).

**Interfaces and concepts.** A `costs` clause in an interface is part of the function's contract, carried in the `.piai` with its `ensures`, and an importer adds the bound at each call as it does for a function of its own module (tests/modules/cost_import.pia). A definition that states no contract takes the interface's (ADR 0077). One that states its own is checked against it: a function `<name>.contract` calls the definition under the interface's `requires`, and the goal "the cost on c is within its bound" at the interface's clause proves that the definition's bound is no larger. A definition with no bound on that counter is an error naming the interface's clause. A concept's requirement can state a bound the same way, which each instance's function proves of its body, and a generic counts its calls of the requirement by it (tests/verify/cost_interfaces.pia, tests/irgen/cost_interface_errors.pia).

**Key weights.** A container is generic over its elements' concepts, so its bounds need theirs. `Eq` (and so `Hash` and `Ord`) and `Pia.Mem.Release`'s `Release` require `weight`, a number per value that bounds the calls and iterations of `same a b` by `weight b`, of `hash a` by `weight a`, and of `release x` by `weight x`, as `Freeing` bounds `close m` by `closing m`. An integer's is 2, the calls of its `hash`, and `option t`'s and `result t e`'s are one more than their payload's, saturating as the counters do. A type that meets them states its own, and the proof of each instance checks it, so a weight too small for a compare with a loop does not prove ([ADR 0062](adr/0062-cost-bounds-in-contracts.md#amendment-2026-12-10-key-weights)). A generic function bounded this way is proved once: its instances read a concrete `same` or `hash` through that type's own bound, which the check of the type's instance already proved within its weight, so they are instances of the generic proof and are not proved again.

**Amortised bounds.** A bound that uses `old` is read at the return, where the parameters hold their final values, with `old` at entry, as an `ensures` is. That lets a bound charge a potential, `costs iterations <= 2 + phi (old v.len) (old (len v.buf)) - phi v.len (len v.buf)`, the banker's method. A caller adds the bound with each `inout` argument's new value and `old` at its value before the call, so a loop of calls proves `spent iterations + phi ... <= 3 * i` as its invariant and the total telescopes. The bound's arithmetic raises its own goals at the call, so the caller must know enough of the callee's new state, by its `ensures`, to show that `phi` grew by at most 2. The callee proved its bound over the state it was called in, and a buffer it writes in place holds its new elements after the call, so a caller reads the bound before the call, unless it names an `inout` scalar's or record's final value, which only the call gives. Then the caller reads it after the call and each `old` in it before, and an `old` there may not pass a whole buffer along, as `h (old xs)` would, since `h` would read its new elements. A bound may not read `old` of a buffer's element (tests/verify/cost_amortised.pia, tests/verify/cost_at_call.pia, tests/irgen/cost_errors.pia, [#1236](https://github.com/pia-language/pia-lang/issues/1236)).

**Not yet** (ADR 0062's later steps): a `spread` in a function with a cost clause, which is an error. tests/verify/costs.pia has proved bounds and a failing one, and tests/irgen/cost_errors.pia and cost_bound_errors.pia the errors.

## Spec functions and lemmas

`let spec f ...` defines a spec function: pure and total, used to say what code means. Contracts, other spec functions and lemmas can call it. Code cannot, and codegen erases it. It cannot loop, write a buffer, `abort`, or call anything but spec functions and pure functions of scalars. A recursive one needs `decreases`, and spec functions cannot be mutually recursive yet. Its body is checked like any function's: its own goals, its `ensures`, and its measure at each recursive call. In its body, as in code, the right operand of `&&` and `==>` is checked where the left holds, and of `||` where it does not, so `b >= 1 && a % b = 0` proves its divisor. Its goals are asked without these guards first, and only a spec function where one of them fails is asked again with them, since a guard brings its left operand into every goal under it (tests/verify/spec_short_circuit.pia). The first, unguarded try is not given the fallback with every axiom of its theories (ADR 0036), since its failure is never reported: a theory whose axioms Z3 finds no model for would otherwise hold the goal to the end of `--solver-timeout` before the guards are asked for. `--goal-times` and `--solver-cost` give such a goal the time and cost of both tries (tests/verify/guarded_spec_fallback.pia). A generic spec function is asked again before its proof over sorts is settled, so a goal its guards prove does not leave it, and every lemma that reveals it, proved again at each instance (tests/verify/spec_short_circuit_generic.pia). A spec function imported from another module's interface comes with its definition, which importers unfold, but its goals are proved once, in its own module, not again in each importer (ADR 0039).

To the solver, `f` is an uninterpreted function `F` with one argument per scalar parameter and two, the array and its length, per buffer. Its SMT name is `spec.` and its symbol, `spec.Pull.nbr`, not a number from the query's counter, and a query declares only the spec functions it applies. Z3's search depends on the names and declarations in a query, so this way a function a module or an import gains changes the cost of no proof that does not use it. A call `f a`, wherever it is, is `F a`, with these facts:

- `F a` is in the result type's range.
- `pre(a) ==> post(a, F a)`: f's postconditions, where its preconditions hold.
- `pre(a) ==> F a = body(a)`: the definition, unfolded once. A recursive call in the body is `F` again, with the two facts above but no definition. `@fuel(n)` on the return annotation unfolds n levels. `@claim("...")` on a lemma's return annotation says what its postcondition claims, and the report uses it in place of "the postcondition holds"; `litmus` names its lemmas that way.

The definition is guarded by the precondition because termination is proved only where the precondition holds, so outside it the body could define `F` in terms of itself. Inside a quantifier, the facts for calls that mention the bound variables become hypotheses of the quantifier. A call that passes a view inside a quantifier is left uninterpreted, and so is a definition with a value the encoding cannot model.

A call in code to a spec function is a goal for its precondition, as for any call. Under `if`s that yield values, its result is `F a` on every path, not only under the `if` that makes the call: the result is read only on that path, and `F a` has its range everywhere, so this is sound, and two sums of calls under such `if`s are then the same terms, which Z3 sees at once instead of splitting cases on every condition. Under a statement `if` or a loop, the result is `F a` only on its path, as the branch's other facts are. In a contract, the call is checked the same way where it is walked, and is a plain term inside quantifiers and `old`.

`let lemma f ...` defines a lemma, which returns unit. It is proved once, like any function, and a call to it is a statement whose precondition is a goal and whose postcondition is assumed afterwards, by the usual rule for calls. Codegen erases lemmas and calls to them. An interface can list a lemma as `let lemma f : (a : int) -> unit requires ... ensures ...` (#305). The lemma is proved once, in its module. An importer calls it as `M.f a`, and that call works like a call to a local lemma: its precondition is a goal at the call, and its postcondition is assumed after it. The interface's contract must follow from the definition's, as for any function: the check calls the lemma, so it assumes what the lemma proved, by induction or otherwise. The interface and the definition must agree on which items are lemmas (tests/modules/lemma.pia). A recursive lemma with `decreases` is a proof by induction:

```ocaml
let spec count (xs : [u8]) (n : usize) (v : u8) : usize
  requires n <= len xs
  ensures result <= n
  decreases n
= if n = 0 then 0 else count xs (n - 1) v + (if xs.[n - 1] = v then 1 else 0)

let lemma split (xs : [u8]) (n : usize) (v : u8) (w : u8) : unit
  requires n <= len xs && v <> w
  ensures count xs n v + count xs n w <= n
  decreases n
= if n > 0 then split xs (n - 1) v w
```

One unfolding proves each step: the lemma's call for `n - 1`, plus `count`'s definition at `n`. Without the lemma, a goal about every `n` needs more unfoldings than any fixed fuel gives.

**Opaque spec functions** ([ADR 0063](adr/0063-opaque-spec-functions.md)). A spec function marked `@opaque` keeps its definition out of every goal: a call `f a` still gets its result type's range and `pre(a) ==> post(a, F a)` from f's `ensures`, but not `F a = body(a)`. f's own goals are unchanged. This is for a spec over a whole stream or table, whose unfolded body would otherwise sit in every goal of a loop that mentions it, including goals that never needed it. `with f, g` after a function's or lemma's contracts reveals f and g in its whole body, and the expression `with f in e` reveals f only in e. A revealed definition is a fact for every call met in the scope, and for the calls already met before it, such as one in the precondition; after the scope, a call with new arguments is opaque again. The intended pattern is to reveal in small step lemmas, never in the loop itself. An imported opaque function stays opaque, since the interface carries `@opaque` with its definition. A goal that fails while an opaque function was left unrevealed has the hint "'f' is opaque here; 'with f' may prove it". `with f, g` reveals all its names before either unfolds, so a call of g in f's body, even under f's quantifier, is unfolded too. A call under a quantifier met before a reveal, such as one in a precondition, stays opaque: to unfold it, state the precondition as an opaque function of its own and reveal that with g, as `Pia.Mem.Map`'s `added` and `kept` do. A generic opaque function is revealed by its generic name: `with nb` reveals `nb` in a generic proof and at each instance, `nb<u32>` included. Opaque functions are also how a quantifier avoids a matching loop: `forall (j in 0 .. n). nb b j`, with `nb b j` opaque for `less b.[j] b.[j + 1]`, gives the solver no `b.[j + 1]` to chase to `b.[j + 2]` and on, which can turn a one-second proof into a timeout. Codegen erases `with` (tests/verify/opaque.pia, tests/verify/opaque_generic.pia, tests/verify/opaque_nested.pia, tests/modules/opaque.pia).

```ocaml
let spec small (x : u8) : bool @opaque = x < 10

let shown (x : u8) : u8
  requires small x
  ensures result < 20
  with small
= x + x
```

Parameters of spec functions and lemmas cannot be `out`, `inout` or `mutable`. `spec` and `lemma` are keywords only between `let` (or `let rec`) and the name ([grammar.md](grammar.md#identifiers-and-keywords)).

**Pure functions of scalars.** An ordinary function with scalar parameters and one scalar result, whose body has no loop, buffer access, `abort` or recursion, and calls only other such functions, always returns exactly what its body computes. A call to one, in a contract, a spec function or code, is its body's value where its precondition holds: with no precondition the call is the body's term itself, and with one it is `if pre then body else F a`. Since that needs no definition as a fact, it keeps its meaning inside an assumed `forall`, as in a callee's `ensures forall (k in 0..result). p xs.[k] = false`. A call in a contract to one without a precondition, whose arguments are loads, constants or other such calls, is specification like the arithmetic around it, so it may be guarded: `result < len xs ==> p xs.[result]` reads `xs.[result]` only where it is in bounds. This is what makes a lambda's body known where it is passed (ADR 0044): the lambda is a private function `lambda@file.pia:line:col`, and the specialisation of the higher-order function calls it. A function object's `apply` is one too once its record is split into fields, and so is a capturing lambda's, which unfolds at the call with the captured values (unless it reads a captured buffer), and so is a call of a generic proof's abstract function, a concept requirement such as `same xs.[result] v` in an `ensures`. So a generic's contract that names a concept function, such as `ensures result = (if less b a then b else a)` in `min`, means `b < a` at the `u8` instance, where `less` is `a < b`, and a spec function over `Ord t` can call `less` (`lex_from` in `lib/Pia/Core/Order.pia`). A call to any other function in a contract is still an unknown value, constrained only by the callee's own `ensures` (tests/verify/pure_calls.pia). A call in a contract to a function with a precondition, such as a spec function, is needed only where its value can matter, so its precondition is a goal, and its postconditions are facts, under the short-circuit guard it sits behind: the right operand of `a ==> b` and of `a && b` where `a` holds, and of `a || b` where `a` does not. `r < len xs ==> ok xs r` checks `ok`'s `requires k < len xs` only where `r < len xs`, as `xs.[r]` would be read there; `ok xs r || r < len xs`, with the call on the left, checks it everywhere (#282, tests/verify/contract_guards.pia). A spec function that returns a record is guarded the same way: once its record is split into one result per field, the call is read wherever any field it gives is read, so its precondition is checked under the disjunction of the guards of the fields read, and `n > 0 && (h n).y = 2` checks `h`'s `requires n > 0` only where `n > 0` (#1307, tests/verify/record_contract_guards.pia). The guard is followed along single uses up to the contract; a call whose value is used twice, or which code reads, is checked unguarded.

**Lemmas proved in Lean** ([ADR 0061](adr/0061-lean-proved-facts.md)). A lemma whose body is `by lean T` is proved by the Lean 4 theorem `T` instead of the solver. It states only `requires` and `ensures`, and callers use it like any lemma. `piac --emit=lean` translates its statement, `∀ params, requires → ensures`, into a Lean `Prop`, together with the spec functions and record types it uses, over `int` and `bool`: a spec function is a `def`, an opaque constant outside its precondition, where Pia says nothing either, and ending by its `decreases` measure, and a record is a `structure`. The `pia_lean_proof` rule (`tools/lean/lean.bzl`) runs the pinned Lean release on the statements and the proofs, checks that `T` has the statement's type, and writes a receipt with the statement hash, the SHA-256 of the Lean text of the statement and of every definition it uses, and the axioms `T` depends on. `piac --verify --lean-receipt=<file>` reads receipts: the lemma's one goal, "the Lean theorem 'T' proves 'l'", is proved `[lean]` when a receipt has its current hash and only Lean's own axioms (`propext`, `Classical.choice`, `Quot.sound`), or, in a file marked `@trusted`, those of `native_decide`, which trusts Lean's compiler, and fails otherwise: `[no receipt]`, `[stale receipt]` when the lemma or anything it uses has changed since, `[axiom X]`, `sorryAx` included, or `[native_decide]` outside a `@trusted` file. Lean never runs in `piac`, the REPL or the language server. A proved Lean lemma is not trusted, but `--trust-report` lists it in a section of its own, with its theorem, toolchain, axioms and statement hash, since it rests on Lean's kernel and on piac's translation of the statement; `--why` names the goals that use it, and a `native_decide` proof is also a trusted item. The object's certificate records it as a `proved lean` line ([abi.md](abi.md#the-certificate-format)). The translation types every literal as `Int`, so a term of literals is never a `Nat`, where `0 - 1 = 0`. A machine integer such as `u8` or `i64` is an `Int` too, as the verifier's never-wrapping bit-vectors are, and its type's range is a hypothesis: of the lemma, before its `requires`, of a spec function's definition, which is `f'outside` outside it, and of a bound variable, `∀ x, range → p` and `∃ x, range ∧ p`. So is a range type's, `int{0..9}`. A literal's suffix, as in `9u8`, only names its type, and `int x` is `x` (tests/lean/bytes.pia). A slice is a `Slice'`, a structure of its length and its elements by index, as the SMT encoding has them: `len xs` is `xs.len` and `xs.[i]` is `xs.get i`, and the length's range and each element's are hypotheses. A fixed array `[t; n]`, such as a spec buffer, is a `Slice'` whose length is `n`. A spec function's guard tests only the length, since an `if` cannot test a `∀`; a statement applies it only to slices whose elements are in range, so its value elsewhere decides nothing (tests/lean/slices.pia). A variant type is an `inductive`, a constructor is its Lean constructor, and `match` is Lean's `match`; a payload of a machine type is an `Int`, and its range is a hypothesis of each value, `match v with | t.C p' => range | _ => True` (tests/lean/variants.pia). It translates only `int`, `bool`, machine integers and range types, slices and fixed arrays of them, records of `int` and `bool`, and variant types that are not recursive, with constructors, `match`, `len`, indexing, `+ - *`, comparisons, the logical operators, `if`, `let`, record literals, fields and updates, calls, and quantifiers in a lemma's contracts; anything else is an `--emit=lean` error (tests/lean, tests/verify/by_lean.pia).

**Reals and Lean models.** `real` is Mathlib's `ℝ`, which is exact, as Pia's spec-only `real` is: a literal is the rational it spells, `(25/100 : ℝ)`, `/` of reals is ℝ's division, and `real n` of an integer is `((n : Int) : ℝ)`. A statement over reals imports Mathlib, so its `pia_lean_proof` target sets `mathlib = "@mathlib//:oleans"`: Mathlib's prebuilt `.olean` files for the pinned commit, which `tools/lean/mathlib.bzl` downloads with `lake exe cache get`, and its receipts name that commit after the Lean toolchain, `leanprover/lean4:v4.36.0+mathlib@<commit>`. A theory can be modelled in Lean, `let model m : T = by lean N`: `T` becomes a Lean `structure` with a field for each sort, abstract function and axiom, and the model `m` the statement `Nonempty T`, which `N` proves by giving the functions, such as `Real.exp`, and proving each axiom of them. `m`'s goal is proved by its receipt like any Lean lemma's, and then `T`'s axioms are not trusted. The theory's functions take and give its sorts, `int`, `real` and `bool` (tests/lean/reals.pia, lib/Pia/Float/Exp.pia). A `pia_library` passes receipts with `lean_receipts`.

## Spec-only `int` and `real`

Two types exist only for specifications ([ADR 0036](adr/0036-library-theories.md), step 1):

- **`int`**, an unbounded mathematical integer. Bare `int` is unbounded, and `int{lo..hi}` is still a range type: a range is written with its braces right after `int`, so the two spellings cannot be confused ([grammar.md](grammar.md)). The verifier encodes `int` as the SMT `Int` sort. An element of a slice read in a spec function's body keeps its type's range, as it does where code loads one: an element of a `[u32]` is between 0 and 2^32 - 1 there, so a sum of them as an `int` does not decrease.
- **`real`**, a mathematical real number, encoded as the SMT `Real` sort. It is not a floating-point type.

They have `+`, `-`, `*`, unary `-` and the comparisons, and `real` also has `/`. All of it is exact, so nothing overflows and no `nooverflow` goal is raised. A real division raises a `nonzero` goal for its divisor where it is walked as code, such as in a spec function's body. An integer literal takes either type from the context, and an `int` literal may be larger than any machine type. A literal with a decimal point or an exponent, such as `0.5` or `1.0e3`, is a `real`, read as an exact rational (`1/2`, `1000`), unless a float is expected there: a suffix such as `0.5f32` makes it a float, which is not a `real` ("Floats" below).

Conversions are exact, so none raises a goal. `int x` turns any integer into an `int`, and an integer also widens to `int` wherever an `int` is expected, as a range type widens to a larger one. `real x` turns an integer or an `int` into a `real`. There is no conversion back: a value of a machine type cannot come from a specification.

```ocaml
let spec half (x : real) : real = x / 2.0

let lemma product (x : real) (y : real) : unit
  requires 0.0 <= x && x <= 1.5 && 0.0 <= y && y <= 2.0
  ensures x * y <= 3.0
= ()

let lemma wide (a : u64) (b : u64) : unit
  ensures int a * int b <= 340282366920938463426481119284349108225
= ()

let halve (x : u8) : u8
  ensures real result <= half (real x) && half (real x) < real result + 1.0
= x / 2
```

`product` is nonlinear, and Z3 decides it with its nonlinear real arithmetic; with `x * y < 3.0` it fails with the counterexample `x = 3/2, y = 2`. A counterexample shows a real as a fraction, and an irrational value from a nonlinear model as a decimal approximation marked `~`.

**Spec-only.** `int` and `real` may appear in spec functions, lemmas, contracts and quantifiers (`forall (y : real). y * y >= 0.0`), and in the arguments of a lemma call. Code may not compute with them. It may only store one in a spec-only place: a parameter, local or record field of a spec-only type, as in `let steps : int = 10` or `t.heap <- Alloc.take t.heap b` ([ADR 0041](adr/0041-allocator-semantics-as-a-theory.md)). The expression stored is checked as spec code, so it may call spec functions. A field of a buffer's records may be spec-only, as `state` is in a buffer of `{ slot : [u16]; state : int }`: it is a buffer of its own, which the verifier sees and codegen erases, so C passes only the other fields (tests/verify/spec_buffers.pia, tests/codegen/spec_state.pia). A buffer whose elements are wholly spec-only, such as `[int]`, is an error, since its length is in code; a spec local of fixed length, `let spec sums : mutable [int; 9] = zeros`, is not ([Spec state](#spec-state)). Any other expression of such a type in code is an error. `let positive (x : u8) : bool = real x > 0.5` gives:

```
positive.pia:1:32: error: this expression has the spec-only type real; int and real can be used only in spec functions, lemmas, contracts and quantifiers, not in code (ADR 0036); code can only store it in a spec-only place, such as a field, local or parameter of that type (ADR 0041)
```

So nothing the program computes depends on a spec-only value. The verifier sees spec-only state like any other, and codegen erases it, along with spec functions, lemmas and contracts (see [codegen.md](codegen.md), "Spec-only state").

**Encoding.** `int` uses the upstream `smt` dialect's `Int` sort and its operations. The dialect has no `Real` sort at our LLVM pin, so the verifier extends it in the smallest way that keeps it the one encoding: `real` is written as a sort named `Real`, and the operations the dialect lacks (Real `+ - * /` and comparisons, `to_real`, and `bv2int` for converting a bit-vector) are declared as functions under their SMT-LIB names and applied with `smt.apply_func`. When the query is exported to SMT-LIB, those declarations and the sort's `declare-sort` are dropped, so Z3 reads each use as SMT-LIB's own interpreted symbol. Declarations of functions and constants the query never uses are dropped too: the encoder declares every spec function of a module that imports a theory, and an unused symbol of sort `Real` alone made Z3 take a bit-vector goal for one over reals, 10,000 times costlier. A machine integer becomes an `Int` as `bv2int` of its bit-vector, less `2^w` when it is negative, since `bv2int` reads a bit-vector as unsigned. A product of two machine integers that are not constants becomes the product of their `Int`s, under a guard of linear bounds that keeps the bit-vector product from wrapping (the operands of a goal always meet it), and the conversion above otherwise. A signed product's conversion, `int r = int a * int b` with `r = a * b` on `i32`s, timed out without this, since the solver had to split on both signs to see that the bit-vector product does not wrap; the unsigned one proved in 33 ms. The int-blasting attempt reads a shift by a constant as the product by its power of two, which is the same bits: int-blasting reads products well, and an assumed postcondition that related `c << 26` to `67108864 * c` sent it searching until its budget ran out. The bit-blaster keeps the shift, which it decides faster ([int_conversions](../tests/verify/int_conversions.pia)). A real literal `n/d` is `(/ (to_real n) (to_real d))`.

## Floats

`f32` and `f64` are IEEE 754 binary32 and binary64. No float operation raises a goal, since IEEE 754 defines every result: an overflow is an infinity and `0.0 / 0.0` is a NaN. A float is its bit pattern, a bit-vector of its width, and the solver knows this much of it:

- A literal is its exact bits, and negation flips the sign bit, so both are exact. So are `to_bits x`, the bits as a `u32` or `u64`, and `from_bits u`, the float a `u32` or `u64` encodes.
- `=`, `<` and `<=` are IEEE's, computed from the bits: a NaN (exponent all ones, fraction not zero) is unordered, so every comparison with it is false, and the other floats are ordered as their magnitudes with their signs are, so `-0.0 = 0.0` and the infinities lie past every finite float. `<>` is not `=`, and `>` and `>=` are `<` and `<=` with the operands swapped.
- `+`, `-`, `*` and `/`, `f32 n` of an integer, and `f64 x` and `f32 x` between the widths are uninterpreted functions of the bits (`f32.add` and so on): the same operands give the same result, and nothing else is known.
- `i32 x`, or any integer type applied to a float, truncates toward zero and raises a `nooverflow` goal, "the float is a number that fits in i32 when truncated": `x` is not NaN and lies strictly between `lo - 1` and `hi + 1` for the type's range `[lo, hi]`, so the C conversion it compiles to is defined. Each bound is compared as the float nearest it inside that interval when it is not a float itself, so `-1.0 < x && x < 256.0` is exactly the goal for a `u8`. The result is uninterpreted, within the type's range.

So a goal that follows from those facts is proved, such as `(x < y) = (-y < -x)`, and a goal that needs what a float operation computes, even one IEEE 754 guarantees such as `x + y = y + x`, fails rather than being proved wrongly. A float in a counterexample is shown as a float, read from its bits, such as `x = nan`. Indices, lengths and integer goals in float code are proved as anywhere else. `tests/verify/floats.pia` has examples of both.

In a function licensed with `@fp(reassoc)` or `@fp(contract)` ([ADR 0012](adr/0012-floating-point-reassociation.md)), codegen may reorder a `+ - * /` with its neighbours or fuse it into an FMA, so the same operands need not give the same bits as the strict operation a contract names. Each licensed operation's bit result is therefore a fresh unknown of its type, and only the contracts' own arithmetic, which is always strict, is uninterpreted as above (`tests/verify/fp_licence.pia`). Where the module uses `to_real`, licensed operations carry order-free real rounding-error and finiteness bounds (below). A type licensed with `@fp`, such as `fast f32`, is a record of one float, which is scalarized away before the verifier, and IRGen writes each of its `+ - * /` as the float operation with the type's flags and `fast x` as the record itself, so its operations, and a loop that sums them from `fast 0.0`, meet the same rules (`tests/verify/fast_types.pia`).

### Floats as reals

Where a contract in the module uses `to_real`, each float also has a real value ([ADR 0038](adr/0038-float-kernels-against-real-theories.md), steps 1 to 4):

- `to_real x` is a spec-only `real`, the exact value of `x` when `finite x` holds and some unknown real when it does not. `finite x` is `x`'s exponent bits not being all ones, so it is exact, and compiles. `eps t` and `tiny t` are exact `real` constants: the unit roundoff, 2⁻²⁴ for `f32` and 2⁻⁵³ for `f64`, and half the smallest subnormal, 2⁻¹⁵⁰ and 2⁻¹⁰⁷⁵.
- A literal's value is its exact rational, negation is exact, a finite float lies within the largest finite magnitude and has the sign its bits say, and IEEE order on finite floats is the order of their values, in code and in the goal of a conversion to an integer. A float chosen by a branch, `if v > 1.0 then 1.0 else v`, has the value of the arm chosen.
- `from_bits u` with a zero fraction and a normal exponent field `E` is the power of two it encodes, ±2^(E - bias), exactly, so `from_bits ((1023 - m) << 52)` is 2⁻ᵐ as an `f64`. The verifier states it as one fresh real per exponent bit, each the last one or the last one times 2^(2^i), so the facts stay linear. A goal that reads a float's fields like this keeps the bit-blaster rather than int-blasting (below), which would turn each field into a division and a remainder: Pia.Float.Exp's `pow2neg` took 33 s of int-blasting budget and proves in 0.2 s. `tests/verify/float_reals.pia` has `pow2`.
- Each of `+ - * /` on finite operands, with a nonzero divisor, gives a result `r` of the exact value `e` with `|to_real r - e| <= eps t * |e| + tiny t` when `r` is finite, and `r` is finite when `|e|` is below the overflow threshold, the largest float plus half its ulp. `f32 n` of an integer is always finite, exact when `|n| <= 2^24` (2⁵³ for `f64`), and otherwise rounded the same way; `f64 x` is exact, and `f32 x` of an `f64` rounds. `i32 x` and the other conversions to integers truncate toward zero: the integer is within 1 of `to_real x`, on the same side of 0.
- Under `@fp(contract)` (without `reassoc`), a contracted `a * b + c` (or `-`) still satisfies the two-rounding bound whether fused into one FMA or rounded twice; if the product `q = a * b` has other runtime uses, the add sees a fresh effective product within `eps * |a * b| + tiny` of `a * b`, so claiming `r` is within one rounding of `to_real q + to_real c` fails. Under `@fp(reassoc)`, a straight-line additive tree of `k` ops over leaves `x_j` has error at most `1.01 * k * eps * sum |x_j| + 1.01 * k * tiny` and is finite when `1.01 * sum |x_j| + (k + 1) * tiny` is below overflow, so cancellation and order-dependent claims fail. A unit-step `for` reduction `s <- s +/- term` from `0.0` of trip count `n` uses Higham's order-free decomposition: for `101 * k * eps <= 1` (`k = n + 1` when `term` is a contracted product, else `n`), each step adds at most `1.01 * k * eps * |term| + c * (1 + g) * tiny` and is finite when `(1 + g) * n * |term| + c * n * (1 + g) * tiny` is below overflow (`tests/verify/fp_reassoc_bounds.pia`).

Float code that may run on the GPU, which is the body of a `@place(gpu)` loop and every function it calls, is proved from the device's float model instead ([ADR 0068](adr/0068-gpu-compute-through-spirv-and-metal.md), section 7). An Apple GPU rounds `+`, `-` and `*` to nearest but may read a subnormal operand as zero and return zero for a subnormal result. So, with `T = 2⁻¹²⁶`, the smallest normal `f32`: a sum or difference is within `eps |e| + 4 T` of its exact value `e`, a product `a * b` within `eps |a b| + T (|a| + |b| + 2)`, each is finite when `|e| + 2 T` is below the overflow threshold, and a comparison agrees with the order of the real values only where they are at least `2 T` apart. Division has no facts there, and is refused in a placed body. The CPU meets every one of these, so what is proved holds wherever the code runs. A contract's own float operations are IEEE's. `piac --trust-report` lists the model once for each placed loop that computes with floats, since it is measured by the litmus battery (`tests/gpu/float_litmus.pia`) and not proved. `tests/verify/gpu_float_model.pia` has a sum, a product and a comparison, each with the claim that holds on the CPU alone and fails here.

This is the standard model of rounding, written without a fresh error variable per operation, so a chain of operations stays a query that Z3 decides quickly. Z3's bit-precise floating-point theory would give `to_real` exactly, but even one order goal through it takes minutes, so it is not used. These facts cost real arithmetic in every query that sees a float operation, which is why a module turns them on only by using `to_real`. A loop keeps its error bound and finiteness in its invariant. `tests/verify/float_reals.pia` has examples: literals, order, one rounding, a two-term dot product, an overflow that is refused, and a bounded sum over a slice.

A loop whose error grows with its length states the bound in its invariant and calls a step lemma, so each goal is the size of one iteration. [`Pia.Float.Error`](../lib/Pia/Float/Error.pia) has these for `f32` (steps 3 and 4): `sum_r` and `dot_r` are the exact sum and dot product of a prefix, `sum_abs` and `dot_abs` the same over absolute values, `gamma n` is `1.01 (n + 1) eps`, which covers Higham's γ for `n + 1` roundings while it is at most 0.01, and `sum_step` and `dot_step` carry the bound through one iteration. Its kernels `sum` and `dot` carry `@fp(reassoc, contract)` so LLVM vectorises them with SIMD FMAs (`fmla.4s` on arm64, `vfmadd` on x86-64-v3) while keeping the exact same `gamma n * dot_abs + 3 n tiny` tolerance contract via order-free step lemmas. A caller weakens that to its own tolerance, as `tests/std/float_error_use.pia` does for a 4096-wide neuron, within 0.001 of its exact value. [`Pia.Float.Matvec`](../lib/Pia/Float/Matvec.pia)'s `matvec y w x` runs `dot` over each row of a row-major `w` and gives every `y.[r]` that bound for row `r`, as the opaque `row_ok w x y.[r] r`, so a loop over rows keeps one fact per row instead of unfolding the sums; `with Pia.Float.Matvec.row_ok` reveals it. A row is the sub-slice `w.[r * n .. r * n + n]`, which the prover treats as one array in a call's precondition and postcondition and in any contract or spec function over the same slice, so a kernel's ensures about the row it was passed is about the caller's row; two calls in code passed the same slice each get their own array, which keeps code goals small. A quantifier-free goal that compares `real i` of an index with reals is int-blasted, since bit-blasting the conversion is slow; quantified ones stay with the bit-blaster, so a loop over a long slice takes seconds per goal.

**Tolerances and derived bounds.** `a ~= e within b` (or `≈`) is `finite a && |to_real a - e| <= b`, written by the parser, so it is proved like the clause it stands for. Without `within`, `a ~= e` in a function's `ensures` asks for the bound the body has. `src/syntax/Tolerance.cpp` follows the body forward: each parameter is at most `|c| + r` in magnitude, from a precondition `x ~= c within r`. A literal is exact, or within `eps t` of itself relative to its size. Each `+`, `-` and `*` adds the error carried in and one rounding of the computed value, as the rounding facts above state it. The result is written, rounded up to three digits, as the clause's `within`. The verifier then proves that clause, so a bound derived wrongly fails rather than being trusted, and `piac --emit=interface` publishes the same literal, `ensures result ~= e within 2.09e-7`, so importers prove from it (tests/modules/tolerance_derived.pia). Calls, division, branches and loops are not followed yet; such a body needs an explicit `within`.

[`Pia.Float.Exp`](../lib/Pia/Float/Exp.pia)'s `exp` (ADR 0067, X2), on `x <= 0`, the range softmax and a stable sigmoid use, is proved within `1e-7 * exp x + 2^-149` of the real exp, and finite, in `[0, 1]` and at least 0.25 for `x >= -0.34`. The real exp is the theory `RealExp`, whose axioms (a Taylor bound, `exp (x + n ln 2) = 2^n exp x` with ln 2 known to 1.1e-10, and a bound below -104) are met by its Lean model, Mathlib's `Real.exp` ([Lean models](#spec-functions-and-lemmas)), so none is trusted. It reduces `x` by `n ln 2` in `f64`, evaluates a degree-7 polynomial by Horner steps, each a lemma that bounds one step's error, scales by `2^-n` one bit of `n` at a time, and rounds once to `f32`; the spec functions the steps share are `@opaque`, so no goal multiplies out the polynomial. Its interface exports `RealExp` as a modelled theory (ADR 0088) with the spec functions its axioms name, and states exp's error against `RealExp.rexp`, so a caller proves from the bound and the axioms, such as `exp x >= 1 + x`, and trusts nothing (tests/std/float_exp_use.pia). The module's 166 goals take 23 seconds. Measured, it is within 5.95e-8 relative of libm's, about half an ulp (`tests/std/float_exp_run_test.c`). A float's truncation to an integer is in the target's range when the float is strictly between its bounds minus and plus one, which the conversion goal proves.

[`Pia.Float.Nn`](../lib/Pia/Float/Nn.pia)'s `softmax` shows the pattern for a claim about a whole output buffer: write it, then prove facts about the sum by induction over the prefix in recursive lemmas (`quot_sum`), with each step a real lemma over opaque spec functions (`qnear`), so no goal unfolds a sum or divides by a variable. Its 156 goals take 16 seconds.

#### Proved sin and cos

[`Pia.Float.Trig`](../lib/Pia/Float/Trig.pia)'s `sin` and `cos` (ADR 0067, X3) are built and proved the same way, for the rotary position embeddings of a transformer. On `f32` with `|x| <= 65536`, which covers every RoPE angle up to a sequence length of 65536 and negative angles too, each is proved finite, in `[-1, 1]`, and within `1e-7` (absolute) of the real function. The real function here is Lean's: the theory `RealTrig` names `rsin` and `rcos`, and its Lean model is Mathlib's `Real.sin` and `Real.cos`, so the bound is relative to Mathlib's definitions, and none of the axioms below is trusted. This is the module's interface, as a caller sees it:

<!-- untested: an excerpt of lib/Pia/Float/Trig.pia, proved by tests/std/float_trig.pia -->
```ocaml
interface Trig = sig
  let spec near : (x : real) -> (c : real) -> (b : real) -> bool
  let theory RealTrig
  let lemma pythag : (x : real) -> unit
    ensures RealTrig.rsin x * RealTrig.rsin x + RealTrig.rcos x * RealTrig.rcos x = 1.0
  let sin : (x : f32) -> f32
    requires finite x && near (to_real x) 0.0 65536.0
    ensures finite result && -1.0 <= to_real result && to_real result <= 1.0
    ensures near (to_real result) (RealTrig.rsin (to_real x)) 1.0e-7
  let cos : (x : f32) -> f32
    requires finite x && near (to_real x) 0.0 65536.0
    ensures finite result && -1.0 <= to_real result && to_real result <= 1.0
    ensures near (to_real result) (RealTrig.rcos (to_real x)) 1.0e-7
end
```

`near x c b` is `|x - c| <= b`. The theory states what the proof needs about the real functions, and `TrigProofs.lean` proves each axiom of it from Mathlib (`Real.sin_add_int_mul_two_pi`, `Complex.exp_bound`, and π known to 20 digits), which `let model reals : RealTrig = by lean TrigProofs.reals` checks through its Lean receipt ([Lean models](#spec-functions-and-lemmas)):

<!-- untested: an excerpt of lib/Pia/Float/Trig.pia, proved by tests/std/float_trig.pia -->
```ocaml
let theory RealTrig = sig
  let spec rsin : (x : real) -> real
  let spec rcos : (x : real) -> real
  let spec qval : (m : int) -> (q : int) -> real
  let spec norm2 : (x : real) -> real
  let axiom qval_def (m : int) (q : int)
    requires -10500 <= m && m <= 10500 && 0 <= q && q < 4
    ensures qval m q = real (4 * m + q) * 1.5707963267948966
  let axiom bounds (x : real)
    ensures -1.0 <= rsin x && rsin x <= 1.0 && -1.0 <= rcos x && rcos x <= 1.0
  let axiom pythag_ax (x : real) @trigger(norm2 x)
    ensures norm2 x = rsin x * rsin x + rcos x * rcos x && norm2 x = 1.0
  let axiom taylor_sin (r : real)
    requires -0.80 <= r && r <= 0.80
    ensures near (rsin r) (tsin r) 3.0e-9
  let axiom taylor_cos (r : real)
    requires -0.80 <= r && r <= 0.80
    ensures near (rcos r) (tcos r) 1.0e-9
  let axiom reduce_sin (x : real) (m : int) (q : int) (r : real) @trigger(rsin x, rsin r, qval m q)
    requires -10500 <= m && m <= 10500 && 0 <= q && q < 4 && near r (x - qval m q) 1.0e-10
    ensures near (rsin x) (qsin q (rsin r) (rcos r)) 1.0e-9
  let axiom reduce_cos (x : real) (m : int) (q : int) (r : real) @trigger(rcos x, rcos r, qval m q)
    requires -10500 <= m && m <= 10500 && 0 <= q && q < 4 && near r (x - qval m q) 1.0e-10
    ensures near (rcos x) (qcos q (rsin r) (rcos r)) 1.0e-9
end

let model reals : RealTrig = by lean TrigProofs.reals
```

Each function reduces `x` by `k (π/2)`, with `k = round (x / (π/2))`, in `f64` to a remainder `r` with `|r| <= 0.80` and within `1e-10` of exact; evaluates the degree-9 Taylor polynomial of sin, or the degree-10 one of cos, in `r²` by Horner steps in `f64`, each a function whose contract bounds that step's error; rotates by the quadrant `k mod 4`; rounds once to `f32`; and clamps to `[-1, 1]`. A lemma, `assemble`, adds up the four errors (reduction, Taylor, the `f64` polynomial and the final rounding) to `1e-7`. As in `exp`, the polynomials (`tsin`, `tcos`) and the quadrant rotations are `@opaque` spec functions, so no goal multiplies out a polynomial, and the Pythagorean axiom fires only on `norm2 x`, when a caller asks for it by calling `pythag`, so linear goals never see it. The module's 211 goals are proved with 0 trusted items (`tests/std/float_trig.pia`), and a caller that imports only the interface proves `sin x * sin x + cos x * cos x` within `1e-6` of 1, again trusting nothing (`tests/std/float_trig_use.pia`):

<!-- untested: needs Pia.Float.Trig's interface; proved by tests/std/float_trig_use.pia -->
```ocaml
import Pia.Float.Trig.Trig

let unit_circle (x : f32) : f32
  requires finite x && Pia.Float.Trig.near (to_real x) 0.0 65536.0
  ensures finite result && Pia.Float.Trig.near (to_real result) 1.0 1.0e-6
= let s = Pia.Float.Trig.sin x in
  let c = Pia.Float.Trig.cos x in
  Pia.Float.Trig.pythag (to_real x);
  s * s + c * c
```

`tests/std/float_trig_run_test.c` runs both against libm across `[-65536, 65536]`, a dense sweep of `[-20, 20]`, and every RoPE angle of the stories260K and stories15M models.

## Spec state

`spec` marks a local or a parameter as spec-only whatever its type ([ADR 0058](adr/0058-spec-buffers.md)). It is how a proof keeps state that evolves with the code, such as a reference implementation run beside a fast one, or the trace of what a loop has written. For now a spec local is a fixed array `[t; n]`, whose length is a constant, and its elements may be machine integers, `bool`, `int` or `real`. `zeros` makes an array of zero elements of the type it is bound at, in code too.

```ocaml
let record (spec log : inout [u16; 64]) (i : int{0..63}) (v : u16) : unit
  ensures log.[i] = v
  ensures forall (k in 0 .. 64). k <> i ==> log.[k] = old (log.[k])
= log.[i] <- v

let twice (a : u16) (b : u16) : u16
  ensures result = a
= let spec log : mutable [u16; 64] = zeros in
  record log 0 a;
  record log 1 b;
  assert (log.[0] = a && log.[1] = b);
  a
```

The rule is the one for `int`: a spec value flows only into spec places and into contracts.

- **Code may write spec state.** `log.[i] <- v` is a spec write. Its index and value are specification, so they may read spec state too, as in `sums.[i + 1] <- sums.[i] + xs.[i]`, and its index is still a goal. A spec local's initial value may be any value of its type, so `let spec snap : [u8; 4] = a` keeps a snapshot of a code array.
- **Only specification may read it**: contracts, loop invariants, `assert`s, lemma calls, and the argument for a spec parameter, also of an overloaded function when every overload takes a spec parameter there (tests/verify/spec_arg_overloaded.pia). Anything else is an error, such as `s.[0]` as a function's result, `sum4 s`, or `if s.[0] = 0 then ...`.
- **A spec parameter the callee writes** (`out` or `inout`) takes a spec local or spec parameter by name, since codegen erases the write: a code buffer passed there would not change at run time, though the proof would say it does. An `in` spec parameter takes any value.

The verifier sees spec state as it sees any buffer: an SMT array, fresh at its `let` (an array of zeros for `zeros`), updated by each store, and fresh after a loop or a call that may write it. A spec write is no effect for a `spread`'s ownership goals: spec state is per-thread. An interface lists a spec parameter as `(spec log : inout [u16; 64]) -> ...`, and it must agree with the definition. Codegen erases a spec local's storage, every write to it, each spec parameter and the arguments calls pass for it, so `record` above is `void record(uint8_t i, uint16_t v)` to C ([codegen.md](codegen.md#spec-only-state); tests/verify/spec_locals.pia, tests/irgen/spec_local_errors.pia, tests/codegen/spec_state.pia).

**Spec fields.** A record field marked `spec`, as in `type { n : u8; spec seen : [u8; 256]; spec total : int }`, is spec state of any type, under the same rule: code may write it (`c.seen.[c.n] <- v`, `c.total <- c.total + v`, or a record literal's `seen = zeros`), and only specification may read it, so `c.owner` as a function's result is an error. This generalises ADR 0048's spec-only fields, whose types had to be spec-only: in a buffer of records such as `[{ spec owner : u8; v : u8 }]`, owner is a buffer of its own that the verifier sees and codegen erases, so C passes only the vs and their length, even with owner first. Codegen erases a spec field from records, buffers of records, parameters and results, and from the values loops and branches carry, so `count_from (z : int{0..15}) : counted`, with `counted = type { n : u8; spec seen : [u8; 16] }`, is `uint8_t count_from(uint8_t z)` to C. As for any record holding an array, the verifier cannot yet encode a loop that carries one (tests/verify/spec_fields.pia, tests/irgen/spec_field_errors.pia).

## Theories

A theory teaches the verifier a domain: new sorts, functions on them with no body, and axioms about them ([ADR 0036](adr/0036-library-theories.md), and the worked examples in [theories.md](theories.md)). Steps 2 and 3 of the ADR are implemented: theories, and models that prove them consistent.

```ocaml
@trusted

let theory Lip = sig
  let sort layer
  let spec in_w : (f : layer) -> usize
  let spec out_w : (f : layer) -> usize
  let spec lip : (f : layer) -> real
  let spec seq : (f : layer) -> (g : layer) -> layer
  let spec residual : (f : layer) -> layer

  let axiom lip_nonneg (f : layer) ensures lip f >= 0.0
  let axiom seq_shape (f : layer) (g : layer)
    requires out_w f = in_w g
    ensures in_w (seq f g) = in_w f && out_w (seq f g) = out_w g
  let axiom seq_lip (f : layer) (g : layer)
    requires out_w f = in_w g
    ensures lip (seq f g) <= lip f * lip g
  let axiom residual_shape (f : layer)
    requires in_w f = out_w f
    ensures in_w (residual f) = in_w f && out_w (residual f) = out_w f
  let axiom residual_lip (f : layer) @trigger(residual f)
    requires in_w f = out_w f
    ensures lip (residual f) <= 1.0 + lip f
end

let lemma block_bound (a : Lip.layer) (b : Lip.layer) : unit
  requires Lip.in_w a = 512 && Lip.out_w a = 512 && Lip.lip a <= 0.5
  requires Lip.in_w b = 512 && Lip.out_w b = 10 && Lip.lip b <= 2.0
  ensures Lip.lip (Lip.seq (Lip.residual a) b) <= 3.0
= ()
```

**What a theory holds.**

- `let sort s` declares a new uninterpreted sort, and `let sort s = t` is another name for the type `t`.
- `let spec f : (a : t) -> r` is an abstract function, with no body. Its parameters are named.
- A `let spec` with a body defines a spec function as usual.
- `let axiom name params requires ... ensures ...` states a fact for all values of its parameters. It has no body.
- A `let lemma` is proved from the axioms, as any lemma is.

`theory`, `sort` and `axiom` are keywords only between `let` and a name, like `spec` and `lemma`.

**Names.** Inside its theory, a member is used unqualified (`lip f`, `layer`). Everywhere else it is `T.x`: `Lip.lip`, `Lip.layer`. An interface lists functions and types, not theories, so a module cannot import another's theory yet ([ADR 0039](adr/0039-module-and-interface-syntax.md)): a theory is used in the file that declares it, and `import T` of such a theory does nothing. A module header's `@trusted` (`module M @trusted`) marks the file like a `@trusted` line. A name the theory does not declare is an error (`the theory 'Lip' has no 'nope'`). A member cannot shadow a name that is visible inside the theory, such as another item, a core builtin like `len`, or a builtin type. A parameter of a member cannot take a member's name either ([ADR 0022](adr/0022-metaprogram-hygiene.md)).

**Spec-only.** A theory's sorts and functions are spec-only, like `int` and `real`. Code cannot compute with them, but it can hold a sort's value in a spec-only parameter, local or field, which is how an allocator tracks `Alloc.heap` (ADR 0041). Codegen erases the theory along with every contract and spec-only value that uses it. A sort has only `=` and `<>`.

**Buffers.** An axiom's parameter may be a buffer of values, `(l : [u8])`, which it quantifies as an array and a length. A call of a theory function passes a buffer the same way, so `Canon.count l k b` names `l`'s contents and length, and the call does not write `l`. A read of the parameter past its length is 0, in the axiom and the model alike, so an axiom cannot claim more of an out-of-range element than the model proves. A query whose axioms quantify over buffers turns off Z3's `auto_config` and model-based quantifier instantiation: with them, a false goal over arrays searched for minutes; without, it fails at once as "the solver gave up" ([theories.md](theories.md#counting-over-a-buffer), tests/verify/theory_buffers.pia). A buffer of buffers is an error, `an axiom's buffer parameters hold values, not buffers`.

**Models.** A model gives each sort of a theory a type and each abstract function a definition:

```ocaml
let summary = type { in_w : usize; out_w : usize; lip : real where lip >= 0.0 }

let model shapes : Lip = struct
  let sort layer = summary
  let spec in_w (f : summary) : usize = f.in_w
  let spec out_w (f : summary) : usize = f.out_w
  let spec lip (f : summary) : real = f.lip
  let spec seq (f : summary) (g : summary) : summary =
    { in_w = f.in_w; out_w = g.out_w; lip = f.lip * g.lip }
  let spec residual (f : summary) : summary =
    { in_w = f.in_w; out_w = f.out_w; lip = 1.0 + f.lip }
end
```

A model must define every sort and every abstract function of its theory, and nothing else, and each function must have the theory's type with the theory's sorts replaced by the model's. `model` is a keyword only in `let model m : T`. Inside the model its members are used unqualified, and they are `m.x` elsewhere.

**The model check.** Each axiom of the theory, with the model's types and functions in place of the theory's, becomes a lemma `m.a`, which is proved like any lemma and reported as `the model 'shapes' meets the axiom 'Lip.seq_lip'`. If every one is proved, the theory is consistent: whatever its axioms prove is true in the model. A model that breaks an axiom fails verification, with a counterexample in the model's values.

**Every carrier has a value** ([ADR 0102](adr/0102-theories-and-models-are-checked-not-trusted.md), section 1). SMT sorts are never empty, so a model whose sort is a type with no values, such as a record whose invariant cannot hold, would meet any axioms, contradictory ones too, and every goal that used them would be proved. So the model check also proves, for each sort, that its type has a value: the solver looks for one that meets the type's refinements and invariant, reported as `the model 'shapes' gives the sort 'Lip.layer' a type with a value`. A builtin scalar such as `u8` or `int`, a range with literal bounds and a buffer have a value by construction and are asked nothing. When no value exists, the model fails:

```
bad.pia:11:3: failed: the model 'empty' gives the sort 'Bad.s' a type with a value [no value meets the type's refinements and invariant]
  hint: a model whose sort has no values meets any axioms, contradictory ones too, so everything that uses the theory would be proved: give the sort a type that has values
```

When the solver cannot find a value in time, name one after the sort's type with `@witness(e)`, as in `let sort layer = summary @witness({ in_w = 1; out_w = 1; lip = 0.0 })`. The witness is then proved to be a value of the type instead, which is a postcondition like any other. See `tests/verify/model_carriers.pia`.

**Field refinements.** A record field may carry a refinement, `lip : real where lip >= 0.0`, in which the field's name stands for the field. It is an implicit `requires` on every parameter of that record type, and of records that contain it, and an implicit `ensures` on every result. So a function that builds the record proves the refinement, and one that takes it may assume it. Models need this: `lip_nonneg` holds in `shapes` because every `summary` has `lip >= 0.0`.

**Record invariants.** A record may carry an invariant over all of its fields, `type { lo : u32; hi : u32 } where lo <= hi`, in which each field's name stands for that field ([ADR 0074](adr/0074-library-types-tensors.md), step 1). It works like a field refinement, and comes after the fields' own refinements, so it can rely on them: a `grid` whose `rows` and `cols` are each bounded can state `where len cells = rows * cols` without an overflow goal. It is assumed of every parameter of the type and proved of every result and of every `out` or `inout` parameter the function hands back, so a function that writes a field must keep it. Field refinements are proved of handed-back parameters in the same way. See `tests/verify/record_invariants.pia`.

**Sealing.** A client of the theory, such as the lemma `block_bound`, uses `Lip.lip` and the other abstract functions, never the model's. Its queries get the axioms and do not even declare the model's functions. So a fact true in the model but not stated as an axiom cannot be used, and changing a model's definitions does not change a client's proofs. A theory lemma is proved from the axioms in the same way.

**Counterexamples in the model.** A goal over a modelled theory is first tried in a copy of its function, called its witness, in which the model's types and functions stand for the theory's. There everything is concrete, so the solver decides it quickly. If it is false there, the model is a counterexample to the axioms as well, since the model meets them, and the report says so:

```
levels.pia:45:3: failed: the postcondition holds
  counterexample in the model 'bits': h = 0
```

A goal with no parameters reports `false in the model 'm'`. A model's counterexample is reported only when the witness query is complete: if it stopped unfolding a recursive spec function at its fuel, the function is uninterpreted past that point, so the model may give it a value its definition does not, and the goal is decided over the axioms instead (#188). Any failed goal whose query stopped at the fuel says so, with `hint: a recursive spec function was unfolded only as far as its @fuel allows ...`, since raising `@fuel` or proving the fact by induction may prove it. If the goal holds in the witness, it is decided over the axioms as above, with the fallback, so a goal that is true in the model but not proved by the axioms still fails. A witness is made for lemmas and spec functions that use a modelled theory, except those that use a theory member a model does not define, such as a theory lemma. The ordinary functions a witness calls are not copied, so their contracts still name the theory's constants; in the witness those constants take the model's values, as in an `@target` function, or a callee's `ensures result = n / Target.cache_line` would give a counterexample in the model that is none (#974, `tests/verify/target_contracts.pia`). This matters for speed: the queries over the axioms have quantifiers, and with them Z3 can search a long time for a counterexample that a concrete model gives at once.

**Trust.** Without a model, nothing proves that a theory's axioms are consistent. So a theory with axioms and no model in the program needs its file marked `@trusted`, on a line of its own, and every axiom is a trusted item. A theory with a model needs neither, and none of its axioms is trusted. A foreign model, whose spec functions are `extern`, needs no `@trusted` either, but piac cannot prove C meets the axioms, so each axiom is a trusted item, `since the theory 'T' has a foreign model, 'm', whose laws are run, not proved`, and `G.laws` tests them against the C ([theories](theories.md#laws-against-a-foreign-model)). `piac --verify --trust-report` lists the trusted axioms:

```
lip.pia:16:3: the theory 'Lip' is consistent: the solver found a witness, a model of its axioms
lip.pia:16:3: trusted: the axiom 'Lip.lip_nonneg', since the theory 'Lip' has no model
...
5 trusted items
```

**`assume` needs `@trusted` too.** Nothing checks an `assume p`, so it is allowed only in a file marked `@trusted` ([ADR 0023](adr/0023-minimal-core-self-hosted-stdlib.md)); anywhere else it is an error that suggests `assert`, a lemma or a `requires` instead. (`addr`, the other construct ADR 0023 restricts, does not exist yet.) Each `assume` is a trusted item. Its assertion is tracked in the unsat core like an axiom's, so `--why` lists the goals whose proofs used it, and the callers of a function whose proof did:

```
next.pia:11:3: trusted: the 'assume' in 'next'
  used by: next.pia:12:5, next.pia:21:3
...
2 of 5 proved goals rest on a trusted axiom or 'assume'; the other 3 are fully proved
```

A goal whose query asserts an `assume` is solved a second time, tracked, to find its core, as for axioms. Files without `assume` are solved exactly as before.

**Consistency of a trusted theory.** A trusted theory, or one whose model is foreign, is checked once, when its file is verified: are its axioms, with the axioms of other theories they use (by the relevance closure), satisfiable? The check has a budget of its own, an rlimit of 5,000,000 or `--solver-rlimit` if that is less, since Z3's search for a model of axioms quantified over machine integers can outlast its timeout ([#1027](https://github.com/pia-language/pia-lang/issues/1027), [tests/verify/theory_check_budget.pia](../tests/verify/theory_check_budget.pia)). The answer is in the trust report. `sat` means Z3 found a witness, a model of the axioms, so they cannot contradict each other. `unknown` leaves the theory unchecked, and the report says so with the solver's reason. `unsat` is an error that names the axioms that contradict each other, from the unsat core:

```
bad.pia:6:3: failed: the axioms of the theory 'Bad' are consistent [they contradict each other: Bad.one, Bad.zero]
```

A theory with a model needs no check: the model is the witness, and its check proves it.

**Which axioms a goal used.** With `--verify-stats`, `--trust-report`, `--check-vacuity` or `--proof-cache`, a goal proved with theory axioms (or an `assume`) is solved a second time with each axiom tracked, and the unsat core of that run names the axioms the proof used. The first run is untracked, because tracking slows the search for a counterexample. Only queries with axioms are solved twice, so every other query is solved exactly as before. Without those flags nothing reads the core, so the second solve is skipped: it can cost far more than the proof (minutes against 2.7 seconds for `tests/verify/size_classes.pia` on Z3 5.4.1), and the goal records every axiom it was given instead. The tracked solve also gives up after 10 seconds, or `--solver-timeout` if that is less, and the goal then records every axiom it was given. No rlimit can stand in for that clock, since Z3 can stall there while barely counting resources, so whether a tracked solve finishes depends on the machine. Its cost is therefore never in `cost`, which stays independent of the machine and of `--jobs` ([#716](https://github.com/pia-language/pia-lang/issues/716)): `--verify-stats` reports the tracked solves on a line of their own, `verify-stats-track: solved=N stopped=S cost=C clauses=K`, where `stopped` counts those the clock gave up on, here and in narrowing the trusted class to unsat cores ([codegen](codegen.md)). The proof cache keeps each core, so a run with `--proof-cache` still tracks. The core is kept in the goal's proof cache entry, as a line `axioms <name>,...` after `proved <cost>`. `--verify-stats` adds `used=...` to each such goal's line. `piac --verify --trust-report --why` lists, under each trusted axiom, the goals that used it. A call to a lemma assumes what the lemma proved, so a goal also rests on the axioms of every lemma its function calls, transitively. The report ends with how many proved goals rest on a trusted axiom. The others are fully proved, even in a file that trusts a theory:

```
trust_checks.pia:16:3: trusted: the axiom 'Good.f_small', since the theory 'Good' has no model
  used by: trust_checks.pia:32:38, trust_checks.pia:38:39
trust_checks.pia:17:3: trusted: the axiom 'Good.g_small', since the theory 'Good' has no model
  used by no proved goal
...
2 of 3 proved goals rest on a trusted axiom; the other 1 are fully proved
```

**Vacuity, opt-in.** A consistent theory can still contradict a goal's own hypotheses: with the axiom `f x < 10`, a lemma that `requires f x > 20` proves anything. So can an `assume` that cannot hold. `piac --verify --check-vacuity` ([ADR 0036](adr/0036-library-theories.md), step 7) finds such proofs. Each goal proved with a trusted axiom or an `assume` is solved again from its hypotheses alone, the same query without its negated goal. If they are unsatisfiable, the goal was proved from a contradiction, and that is an error naming the trusted items in the unsat core:

```
vacuity.pia:25:3: proved: the postcondition holds [smt]
vacuity.pia:25:3: failed: the proof is not vacuous [its hypotheses contradict each other, so 'the postcondition holds' was proved from a contradiction: Good.f_small]
vacuity.pia:30:3: failed: the proof is not vacuous [its hypotheses contradict each other, so 'the postcondition holds' was proved from a contradiction: the 'assume' at vacuity.pia:31:3]
```

A goal whose proof used nothing trusted is not checked: if its own preconditions contradict each other, that is the contract's business, and a goal in unreachable code is proved for the same reason. A vacuous goal is not proved, so its op is not marked proved and codegen refuses it like any failed goal. Finding a contradiction is usually quick, but showing that hypotheses with quantified axioms are satisfiable can mean a long search for a model. So each check has a budget of its own, ten times the resource count of the goal's proof and at least a million, within `--solver-rlimit`. A check the budget cannot decide leaves the goal proved, and piac prints a note with how many there were. The check costs one more query per goal it checks, which `--verify-stats` reports as `verify-stats-vacuity: checks=N vacuous=V unknown=U cost=C`. It is meant for CI and audits, not for every edit.

**`import M trusting`.** An importer accepts a trusted theory as a whole with `import M trusting`. There is no list of axioms to grant, and it is written only in the source, so it works the same in a file and in the REPL. `trusting` is a keyword only at the end of an import. Interfaces do not carry theories yet, so today the only theory a module can name in an import is its own, where `import T trusting` changes nothing: T is trusted there already. The grant is recorded, and the trust report lists it (`trusting the theory 'Ideal'`). The check that an import of another module's trusted theory needs `trusting` comes when interfaces can export theories.

**Encoding.** A sort is an uninterpreted SMT sort named after it (`(declare-sort Lip.layer 0)`), and an abstract function is a `declare-fun` under its qualified name (`Lip.lip`). The function's result is assumed to lie in its type's range. An axiom is an `smt.forall` over its parameters, `requires ==> ensures`, with each trigger as a pattern. The export cannot name an assertion, so the verifier adds the name afterwards as `(assert (! ... :named |Lip.seq_lip|))`. An axiom with several triggers is asserted once per trigger, under `|Lip.residual_lip#2|` and so on, since the export writes the terms of one quantifier as a single pattern.

**Triggers.** The solver instantiates an axiom where a term matches one of its triggers. `@trigger(seq f g)` sets one, and `@trigger(t1, t2)` sets a pattern of several terms that together mention every parameter. Otherwise `piac` infers them as Z3 would: every smallest call of a theory function that mentions all the parameters. It leaves out a term that would loop, one where the axiom holds a larger instance of it. An example is `in_w f` in `residual_shape`, which also holds `in_w (residual f)`: each instance would make the next, so the trigger chosen is `residual f`. An axiom with no such term is an error at its definition. `--verify-stats` prints each axiom's triggers:

```
verify-stats-axiom: Lip.seq_lip triggers=(Lip.seq f g)
verify-stats-axiom: Lip.residual_lip triggers=(Lip.residual f)
```

**Only the axioms a goal needs.** A query starts with the theory functions its goal's walk applies. An axiom is added when every function in one of its triggers is in the query. The functions it brings can add more, until nothing changes. A query that applies no theory function gets nothing, so it is the same, byte for byte, as without theories. Leaving out an axiom only removes a hypothesis, so a proof found this way is a proof. If the goal is not proved, it is solved again with every axiom of every theory whose functions it mentions, and the counterexample comes from that run, so it is never spurious because an axiom was missing. The proof cache keys that run by its own query. `--verify-stats` prints the axioms each goal was given, and marks the goals that needed the fallback:

```
verify-stats-goal: lip.pia:31:3 axioms=Lip.lip_nonneg,Lip.seq_shape,Lip.seq_lip,Lip.residual_shape,Lip.residual_lip
verify-stats-goal: closure.pia:33:45 axioms=Counter.value_small,Counter.label_one fallback=all
```

These lines have their own prefixes, so `tools/bench` still reads the single `verify-stats:` line.

**Not yet.** These come in the ADR's later steps:

- models in another module, found by the ADL rule, and the `trusting` check on imports between modules, once modules can import one another;
- trust recorded in proof certificates ([ADR 0024](adr/0024-published-proof-certificates.md)), which are not built yet;
- `--check-vacuity` (step 7).

A counterexample over the axioms shows a value of a sort as Z3 names it (`b = Lip.layer!val!0`). It does not yet show the theory functions' values at it.

## `spread`

A `spread i in lo .. hi do ... done` runs its iterations at the same time ([ADR 0060](adr/0060-spread-v0-ownership-and-runtime.md)). The verifier walks one arbitrary iteration, as for a `for` loop, and adds a goal at every access to a buffer the body writes: the iteration owns the cell. By default iteration `i` owns cell `i`; `@owns(buf, owner)` on the `spread` gives the cells of `buf` with `owner.[c] = i` instead. These goals imply that no two iterations touch the same cell, since an owner is a function, so no goal compares two iterations. The body may not assign a variable declared outside it, and may only index a buffer it writes.

A `spread`'s `ensures p` is proved at the end of one iteration, after every cell that another iteration owns has been given an unknown value, so it holds whatever the other iterations write; after the loop, `forall (i in lo .. hi). p` is a fact. A function with `@owns(buf, owner, b)` after its return type touches only the cells of `buf` with `owner.[c] = b`: every access to `buf` in it is that goal. A `spread` may pass a buffer it writes to such a function, if its own `@owns` names the same owner, and the call's goal is that its `b` is the iteration (tests/verify/spread.pia, tests/verify/spread_ensures.pia, tests/irgen/spread_errors.pia).

After a `spread` over `lo .. hi`, the cells that no iteration of the range owns keep their values ([ADR 0068, section 9](adr/0068-gpu-compute-through-spirv-and-metal.md)): with the identity owner those are the cells outside `lo .. hi`, and with `@owns(buf, owner)` the cells whose owner is outside it. An iteration writes only the cells it owns, so this holds on the CPU and on the GPU. It lets a spread over one range, such as one wave of the sediment pull step, promise that the cells of every other range are unchanged (tests/verify/spread_frame.pia).

A spec function over a buffer may say which cells it reads, `reads xs.[lo .. hi]` ([ADR 0060](adr/0060-spread-v0-ownership-and-runtime.md), section 3). piac then writes its frame lemma `f'frame`, for two buffers that agree on the footprint `f` gives the same result, and proves it by induction on `f`'s own `decreases`, asserting that every element `f` reads is in the footprint. Where a buffer changes outside a framed call's footprint, by a store or by a `spread`'s forgetting of the cells other iterations own, the verifier states that the call on the new contents equals the call on the old, so a sum over a range survives writes elsewhere with no lemma by hand (tests/verify/frames.pia). After a call that writes the buffer, it states the same wherever the new and old contents agree on the footprint, which the callee's ensures may say, such as `forall (k in 0 .. len xs). k <> i ==> xs.[k] = old (xs.[k])` (tests/verify/frames_calls.pia). An exported spec function keeps its `reads` clause in its interface, on a line of its own since `reads` is a keyword only there, so its importers keep its value across their writes too (tests/modules/reads_export.pia).

### Collectives

A call of a `@collective` function in a spread body is a collective: every iteration of the spread joins it ([ADR 0086](adr/0086-spread-collectives.md)). Before any goal, piac checks that every iteration reaches them in the same order: every `if` condition and `for` range around a collective, and every argument it does not gather, must be uniform, the same in every iteration, so the walk of one iteration covers the walk of all. A `while` around a collective, `?` in such a body, and a per-iteration value that crosses a collective are rejected (tests/irgen/collective_errors.pia).

In the one iteration the verifier walks, each collective is a barrier: every cell another iteration owns, of every buffer the spread writes, is forgotten there, and on entering and leaving an `if` or `for` that holds one. Each gathered argument becomes a fresh spec buffer over the spread's range, of which the iteration knows its length, `hi - lo`, and one cell, its own argument at its position `i`. Those two facts are how an argument binds to a gathered parameter `xs : [t; r]`, whose body assumes the same two of `r`: `len xs = r.hi - r.lo`, and `r.lo <= r.hi`. The precondition is a goal over the buffer, so `sum`'s `len xs < 2^32` is a goal on the range, and the postcondition is assumed of the fresh result, so `sum x >= x` follows. In the collective's body, `xs.[k]` reads the cell at position `k`, with the goal that `k` is in `r`. After a collective that takes a buffer `b` the spread writes, a read of `b` needs no ownership goal, and a write of `b` is an error, until the next collective (tests/verify/collectives.pia).

When every iteration can compute the gathered argument from shared data, the iteration knows every cell, not just its own (ADR 0086's amendment of 2026-11-30). The argument must read only the spread's variable, loop variables around the call, names bound before the spread, literals and cells of buffers the spread does not write or the last collective published, under comparisons, `&&`, `||` and `if`. IRGen then assumes `forall (i' in lo .. hi). xs.[i' - lo] = arg[i := i']` of the fresh buffer, so a collective whose precondition describes every cell, `forall (k in r.lo .. r.hi). xs.[k] = f k`, has that precondition proved, and its exact postcondition is known in the spread. A buffer the last collective published is written by no iteration until the next one, so that next barrier, and the spread's end, forget none of its cells. A spec function or lemma may take a `range` parameter, to name a fold over a gathered array: `Pia.Par` has `sum_upto r xs j`, and `sum`'s postcondition is `result = sum_upto r xs r.hi`.

An invariant of a `for` that holds a collective is shared ([ADR 0089](adr/0089-shared-loop-invariants.md)). At each collective in the loop's body, after the barrier forgets the others' cells, the invariant is a goal for this iteration, "the loop invariant holds for this iteration at the collective, whatever the others write", and then `forall (q' in lo .. hi). I[q := q']` is assumed: every iteration has proved its own instance in the same state, and none writes another's cells. IRGen emits both, the goal as an assertion and the instances as an assumption, so the verifier sees nothing new. The invariant may name only shared things, the spread's variable, the loop variables around the collective, names bound before the spread and spec functions; a value the iteration computed is rejected (tests/irgen/collective_errors.pia).

## Solver strategies and tactics

Two ways to help a proof the solver cannot find, or finds slowly ([ADR 0036](adr/0036-library-theories.md), step 6). Neither can make a wrong proof.

**`@solver(...)`** on a lemma, a function or a theory chooses the Z3 strategy for its goals. `@solver(nlsat)` uses Z3's strategy for nonlinear real arithmetic (`qfnra-nlsat`), and any other name is one of Z3's tactics, such as `@solver(smt)`. `@solver(tactic = "...")` takes a combination in SMT-LIB's syntax for `check-sat-using`: `(then t1 t2 ...)`, `(or-else ...)`, `(par-or ...)`, `(par-then ...)`, `(repeat t n)`, `(try-for t ms)` and `(using-params t :key value ...)`. An unknown tactic is a compile error. Avoid `try-for` in code that is built: it stops on the wall clock, so a goal it proves on an idle machine can fail on a loaded one, while the rlimit (`--solver-rlimit`) that bounds every goal gives the same answer everywhere. On a theory, `let theory T @solver(nlsat) = sig ... end`, it applies to each member without its own `@solver`, and to the checks of its model and of its consistency. `--dump-smt` shows the strategy as `(check-sat-using ...)`.

```ocaml
let lemma product (x : real) (y : real) : unit @solver(nlsat)
  requires x > 1.0 && y > 1.0
  ensures x * y > 1.0
= ()
```

A strategy changes only how a query is solved. Any tactic Z3 runs is sound, so `unsat` is still a proof, and a strategy that gives up leaves the goal failed, never proved. The strategy is part of the proof cache's key, so a goal proved one way is not taken as proved another way. The unsat core that says which axioms or `assume`s a goal used ([Trust](#theories)) is still found with Z3's default solver.

An error inside Z3, such as an assertion of its own that fails, fails only the goal it was solving, as `failed: ... [the solver failed: <Z3's message>]`; every other goal is still reported. piac carries a fix for one such Z3 bug: int-blasting (`(using-params smt :bv.solver 2)`) a query that mixes bit-vectors and reals freed a term it still used ([#371](https://github.com/pia-language/pia-lang/issues/371)).

**Tactics.** `@by(t args)` on a lemma runs the metaprogram `t` on the lemma's goal and returns proof steps, which go before the lemma's body and are proved like steps written by hand ([meta.md](meta.md#tactics)):

- a lemma call, `l x`, whose precondition is a goal and whose postcondition is known afterwards;
- an `assert p`, a goal that is known afterwards;
- a case split, `if c then assert p else assert p`;
- an instance of a quantified fact, as a lemma call or an `assert` at particular arguments;
- `fuel n`, a hint rather than code: it puts `@fuel(n)` on the lemma, which unfolds every spec function at least `n` levels in the lemma's goals. `@fuel(n)` can also be written on a lemma by hand.

A tactic must terminate and be pure, by the rules for type-level metaprograms ([ADR 0035](adr/0035-substitution-failure-and-total-constraints.md)), so what a proof means never depends on a step budget or on the rest of the program. This is the LCF approach: the tactic is outside the trusted base, since everything it writes is checked. [theories.md](theories.md#clocks-a-proof-written-by-a-tactic) shows a tactic that writes a proof by induction.

**Proof by reflection** is not implemented yet. It needs a datatype of formulas, and recursive types are not supported yet ([status.md](status.md)). The plan is in ADR 0036: a total spec function `decide : formula -> bool` with a soundness lemma `decide f ==> eval f` proved once, and a tactic that reifies the goal into a `formula` and proves it from `decide f = true`.

## Generic functions

A generic function is proved once at its definition, over its type parameters, and its instances are then proved by that proof ([ADR 0043](adr/0043-generic-definitions-proved-once.md), steps 1 and 2).

- **Encoding.** The definition check ([ADR 0034](adr/0034-concepts-and-overload-resolution.md)) generates the body with each type parameter as a stand-in, a record with no fields. When the body is parametric, that function is kept as the generic's proof, marked `pia.generic_proof`, with the instances it makes at the stand-ins (`lex_from<t>`). ScalarizeRecords converts these functions after the rest of the module, keeping each stand-in as a leaf, so a record or variant over a type parameter, such as `lease t` or `option t`, is its fields there as anywhere else (#770). The verifier encodes each stand-in as an uninterpreted sort, `generic.t`, and a buffer of one as an array of that sort. Codegen erases them.
- **Concepts.** Each requirement of the constraints is an uninterpreted function of a theory named after the concept at the stand-ins, `Ord<t>.less` (in full, `Pia.Core.Order.Ord<t>` for an imported concept), so a call in code and one in a contract are the same term. Each requirement's contract, `Ord<t>.less.contract`, and each of the concept's laws, `Ord<t>.less_transitive.law`, is an axiom of that theory (step 3), with the relevance closure of any theory ([Theories](#theories)); a law whose hypotheses chain calls, like transitivity's, is triggered by all of them together, and one the solver could not instantiate is left out. None is trusted: the use check proves each at every type that meets the concept. An instance rests on the use checks at its types instead, so where one of those rests on a trusted item, such as a foreign function's contract, the instance and its callers are trusted too (tests/std/generic_use_check_trusted.pia). A proof gets only the axioms of the concepts its own constraints promise. A requirement that writes a parameter or returns a record, such as `Pia.Mem.Pool.Freeing`'s `take (m : inout mutable a) (n : usize) : result (lease t r) oom`, is not a function of the theory: the proof calls it as it calls an imported function, on its `requires` and `ensures`, which the use check also proves of the function that meets it, and an instance's call of that function counts as the proof's call (#770, tests/verify/generic_records.pia). Its cost is the concept's to bound: a generic whose `costs` clause counts calls that reach such a requirement with no bound on that counter is proved at each instance.
- **Imported generics.** An importer does not prove an imported generic again: its module proved it, and a build of the module requires that (ADR 0039). The importer keeps the proof only to match its own instances against it, so they are discharged too. A generic over another module's concept calls the concept's functions by their own names, `same`, and an importer's instance finds them in the concept's module, `Pia.Core.Order.same`. Neither does a generic of the importer's own that calls one: the callee's body at the caller's stand-ins, `Pia.Core.Order.max<k>`, is its module's proof with the type parameter renamed, so it is taken as proved, and only the caller's own goals are solved (#714, tests/std/order_generic.pia). The same holds for a generic calling another generic of its own module: the callee is proved once, at its definition, and the caller's proof holds only if the callee's does. A recursive callee is the exception, since its termination goals are at the calls it makes of itself, so its copy is still proved inside the caller's proof (tests/verify/generic_calls.pia). A call the generic makes at concrete types, `first ys` with `ys : [u32]` in a generic over `k`, is not part of its proof over sorts: `first<u32>` is an ordinary instance, made and compiled once for every caller that needs it, here or in an importer (#815, tests/verify/generic_concrete_call.pia). A generic that calls one proved only at each instance, such as one that takes `size_of` its type parameter, is proved at each instance too, since the callee's copy at the stand-ins has no size to reason with; and when a generic's proof over sorts is dropped, the instances its check made go with it, so each instance of the generic makes its own (#1292, tests/verify/generic_per_instance_callee.pia, tests/verify/generic_partial_instance.pia). A generic over an imported concept is proved once whatever its type parameter is called; the concept's own parameter name, `t` in `Ord (t : type)`, does not leak into the caller's proof.
- **`old` in a lemma's arguments.** A lemma's arguments are spec, so they may name the state on entry: `exchange` asserts `swapped_count (old xs) xs i j (len xs)`, a spec function whose contract relates how often each value occurs before and after, and so ensures it keeps every count.
- **`old xs` as a spec argument.** A whole slice in its state on entry, `old xs`, may be passed to a spec function or indexed, `(old xs).[k]`, as in `ensures result = kept (old xs) v (len xs)`: it is the slice's memory on entry with its length, which a slice keeps, so `len (old xs)` is `len xs`. A buffer of slices passes its elements' lengths on entry too, so after a call writing a record `g` that holds one, `used (old g) z` is the same value as `old (used g z)` and meets the callee's frame (#1130, tests/verify/old_record_slices.pia). A record's slice field is a parameter of its own once records are split into fields, so `old g.st.slot` in a callee's `ensures` is the field's memory before the call, at the call as in the callee's own proof (#1304, tests/verify/quantified_unknowns.pia).
- **Spec facts at computed arguments.** A spec function's definition and its `ensures` are claimed of a call only where its proof covers them: its precondition holds and each integer argument the spec body computed, such as `k - 1`, is in its parameter's type. Spec arithmetic is exact, so unfolding `cnt xs (k - 1)` at k = 0 makes a call at -1, where `requires k <= len xs` holds; without the range, `ensures result <= k` there contradicted the result's type, and every goal in its scope was proved (tests/verify/spec_arg_range.pia). A parameter is in its type only where the call being unfolded is, so one whose own argument was computed, passed on unchanged, carries that guard on: unfolding `s (k - 1)` at k = 0 meets `cap k` in `s`'s `ensures` at -1, where `cap`'s definition `cap (0 - 1) = -2` beside its result range proved `false` (#958). A callee already guarded, by a precondition or a computed argument, takes the parameter's range into its guard; one with neither gets the parameter held to its type, itself where it is inside and the type's least value where not, so its facts stay plain equations, which the solver substitutes away (tests/verify/spec_out_of_range.pia). A callee that is not recursive, has no `ensures` and returns only booleans needs neither, since its facts cannot contradict at any argument. Loads, constants and an imported function's results are in their types already, and so are parameters outside such an unfolding, one widened into a wider parameter type, and `old` of one, which is what lets `identical xs.[m] (old (xs.[m]))` under a `forall` be taken on its contract, as in `Pia.Simd.store` on integer lanes (`tests/std/simd.pia`).
- **Facts under an assumed quantifier.** The definitions and contracts of the functions a quantifier's body calls, instantiated at its bound variables, are hypotheses of the quantifier, and are also asserted on their own as a `forall`: they hold for every value, so this is sound whatever the quantifier's polarity, and an assumed `forall k. if same old.[k] v then ...` from a callee's contract then tells the caller about each element. Without it, the solver would have to prove `same`'s contract at each element before it could use the quantifier, which it cannot. A quantifier with several bound variables, `forall (i in 0 .. m) (j in 0 .. n)`, is one quantifier inside another: the inner one's definitions are asserted under all of them, `forall i. forall j. defs`, and never as a hypothesis of the outer one, where the solver would have to prove that `forall` before it could use the body (#718; tests/verify/quantified_defs.pia, tests/modules/quantified_call.pia).
- **Closures with no captures.** A lambda that captures nothing, passed as a function object, is a record with no fields, which has one value: the verifier gives such a record an uninterpreted sort and one constant, so a spec function such as Search's `count_where` can take the closure, and the closure's `apply` unfolds to the lambda's body in a contract.
- **Imported functions in specs.** An imported function of scalars is, to the verifier, an uninterpreted function that meets its interface contract, since its body here is only that contract. So an imported spec function that calls one unfolds at the importer: `Pia.Core.Order.lex_from<u8>` calls Order's `less` on u8, whose contract says it is `<`, and an importer proves that the empty slice is before every other.
- **Equality.** `=` and `<>` on values of a type parameter, which contracts may write, are equality in its sort (a call of `pia.eq<t>` that the verifier encodes as SMT equality). Any model reads that as equality of the instance's values, so a proof that uses it holds at every instance.
- **Interfaces.** An interface that lists a generic function with its definition's contract exactly has nothing to check: importers instantiate the definition with that contract. One that states a different contract is checked against the definition, as a monomorphic function's is: a generic lemma `<Module>.<Interface>.<name>.contract` with the definition's parameters assumes the interface's `requires`, asserts the definition's ("the interface 'G' gives the precondition of 'f'"), and ensures the interface's `ensures` of a call; with a `costs` clause, or a parameter the function writes, it is a function with the interface's contract whose body is the call. It is proved once, over the type parameters. A promise the definition does not keep fails at the interface's clause. When the check cannot be proved over the type parameters, as for a generic that makes a record of its type parameter, the interface's contract must be the definition's exactly, and anything else is an error (#725, tests/verify/generic_interface.pia, tests/irgen/generic_interface_errors.pia).
- **Instances.** Generic proofs are solved first. When every goal of a generic's proof holds, each instance whose body is the generic's is not proved again: the report gives it one line, `proved: 'lex_compare<u8>' is an instance of the generic proof of 'lex_compare' [generic]`. An instance is the generic's body when its calls are the proof's, one for one: each call of a concept's function goes to a function that returns (no `while` without a measure, no recursion without one, and the same of what it calls), each call of another generic at the type parameters goes to that generic's instance, a generic lemma's included, and every other call to the same function. A generic lemma's instance is discharged by the lemma's proof in the same way, so the kernels of `Pia.Mem.HashMap`, which call lemmas at every step, are proved once (tests/verify/generic_lemma_calls.pia). A call that resolves to a more specific overload at the instance's types makes the instance a body of its own, proved at its types. So is an instance of a generic whose proof failed, was not selected by `--verify-only`, or fell back. Calls into an instance still prove its precondition at the call, as for any function. The types meet the concepts' laws and requirement contracts because the use check proves those at each type, and a failure there still fails the program.
- **Reports.** The proof's goals are reported at the generic's lines with `[generic]`. A generic with a false contract fails at its definition even if nothing instantiates it, with a counterexample over its sort (`a = generic.t!val!0`). `--verify-stats` adds `generic=`, the proof goals, and `instances=`, the instances its proofs discharged.
- **Fallback.** A generic the verifier cannot prove over sorts is proved only at its instances, and the report says why, as `not proved generically: 'f' is proved at each instance, since ...`. In step 1 that is a generic whose signature applies a type-level metaprogram to a type parameter, one with a `where` predicate that is not a concept, one that takes, makes or returns a record with no fields beside its type parameters, and one whose cost reaches a requirement the concept gives no bound. So is any body that applies an operation other than a call, a return, an `if`, a loop, a load, a store, a slice, a length, making a record or reading its field, or an empty buffer to a value of a type parameter. Records and variants over type parameters, `option t`, `pair a b` or a container's `vec t a`, and requirements that write or return records, were reasons to fall back before #770. The classifier errs towards falling back, which is today's behaviour.

## Higher-order functions proved once

A higher-order function is proved once, like a generic (ADR 0044, step 6): its function parameters are values of types that meet a concept whose `apply` is uninterpreted and has the arrow's `ensures` as an axiom. Each specialisation at a lambda, a named function or a function object is reported as an instance of that proof, `'find[lambda@f.pia:12:9]' is an instance of the generic proof of 'find#proof'`. A law of a function parameter in a contract, `requires Pia.Fn.strict_weak_order less`, is part of the copy: it is applied to the abstract `apply`, and the law's spec function at the proof's stand-in and at an instance's argument count as the same call when the instance is discharged, so an insertion sort over any strict weak order is proved once and its instances at `a > b` or at Pia.Core.Order's `less` are discharged. A copy whose check or proof fails is reported as `not proved generically`, with the goal or error that stopped it, and its specialisations are proved each; a module with no specialisation of its own does not pass silently. A function the copy calls that is itself proved once is not proved again inside it: the call is discharged by that function's own proof, so a chain of such calls (`sort`, `make_heap`, `sift_down`) is proved once along the chain, and an importer's specialisations along it are each an instance of its proof. An arrow's `requires` is part of the copy too: a concept requirement's precondition is a goal at each call in a generic body, and its axiom holds where the precondition does, so `apply_twice (f : (y : u8) -> u8 requires y < 200 ensures result > y)` is proved once. Arrows with `inout`, and functions whose copy is not parametric, are still proved per specialisation.

## Choosing overloads by precondition

Overloads with the same parameter types are told apart by their preconditions (ADR 0034). IRGen leaves a call between them open: a `func.call` of the least specific one, with every candidate, most specific first, in `pia.overload_candidates`. Before verification and code generation, `resolveOverloads` decides each open call. For each candidate but the last, it encodes the calling function with the call retargeted to that candidate and asks whether each of its preconditions holds at the call, from everything known there: the caller's `requires`, the branches the call is under, loop invariants and earlier calls' `ensures`. The first candidate whose preconditions are all proved is called. If none is, the call keeps the least specific candidate, whose precondition is then an ordinary goal. This runs in every build, with or without `--verify`, and `--verify-only` does not limit it. Each query uses the proof cache like any goal.

## Limits of v0

- **Loops whose bounds or loop-carried values cannot be encoded** have every goal inside reported as `skipped`, and what they compute or write is unknown afterwards.
- **Calls through a function reference** (ADR 0071) are outside the call graph that finds cycles, so recursion through one needs its own termination rule.
- **The Presburger stage** decides a goal only when it is proved: a goal it cannot prove goes on to Z3, which gives the counterexample, rather than FPL's own sample point. Dependence distances for the vectoriser and an FPL witness for disjointness of concurrent tasks come later ([#791](https://github.com/pia-language/pia-lang/issues/791), [#76](https://github.com/pia-language/pia-lang/issues/76)).
- **A call to an ordinary function inside a contract** stands for a value that meets the callee's postconditions, and inside a quantifier for an unknown value. To say what a function means in a contract, use a [spec function](#spec-functions-and-lemmas).
- **Ops the verifier does not model** produce unknown values of their types, which is sound but may cause failures. Inside a quantifier, an unknown that reads the bound variables is a fresh function of them, so each instance has a value of its own: one constant would say every instance is the same, and a callee's `ensures forall (k in ..)` assumed at a call would prove false goals ([#1304](https://github.com/pia-language/pia-lang/issues/1304), tests/verify/quantified_unknowns.pia).
- **Interval analysis** is local to each goal. Extending MLIR's integer range analysis, so that ranges flow through control flow, comes later.
