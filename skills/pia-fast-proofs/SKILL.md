---
name: pia-fast-proofs
description: Prove only the part of a Pia program you changed, quickly, with `piac --verify-only`, `--proof-cache`, `--jobs` and `--verify-stats`, and decide whether slicing helps. Use when a full `piac --verify` is slow, when iterating on one function in a large file, or when checking proof build-time cost.
---

# Proving a subset fast

Proof time is a tracked benchmark in Pia (ADR 0032, [docs/verifier.md](../../docs/verifier.md#parallel-sliced-and-cached-proving)). Goals are listed on one thread, then encoded and solved in parallel, one Z3 context per thread, and the result of every goal is the same on any number of threads. Use these levers in this order.

## 1. Select only the goals you are working on

`--verify-only=<spec>` proves only the selected goals. It repeats, and implies `--verify`:

```sh
piac --verify-only=settle streams.pia.md          # one function
piac --verify-only=edges.pia:41 edges.pia         # the goals on one line
piac --verify-only=streams.pia.md streams.pia.md  # one file (module)
```

A function's name selects all its overloads; `'sqrt(f64)'`, quoted for the shell, selects one. A generic function's name selects its proof over its type parameters, which is checked once. Earlier goals are still *assumed*, as in a full run, so a selected goal holds or fails as it would in the whole file. Its cost can differ, though: a selective run makes fewer instances of imported generics, which moves where spec functions are declared in the query, and Z3's search depends on that order. One goal cost 127M selected and 372M in the whole file (#1947), so judge a proof-cost change by a full run of the file (or `tools/bench/goal.py`), which is what CI's gate measures. Unselected goals are left out of the report, and their queries are never built, nor are the definition checks of imported generics no selection reaches, so selecting your own functions in a file that imports a big library skips most of the library's cost. A selective run never generates code: always finish with a full `--verify` (or a build) before you call the work done.

<!-- example: two.pia -->
```ocaml
let clamp (lo : i32) (hi : i32) (x : i32) : i32
  requires lo <= hi
  ensures lo <= result && result <= hi
= if x < lo then lo else if x > hi then hi else x

let halve (x : u32) : u32
  ensures result <= x
= x / 2
```

```console
$ piac --verify-only=halve two.pia
two.pia:8:5: proved: the divisor is not zero [intervals]
two.pia:8:5: proved: '/' does not overflow u32 [intervals]
two.pia:7:3: proved: the postcondition holds [presburger]
3 proved, 0 failed, 0 skipped
```

## 2. Cache proved goals

`--proof-cache=<dir>` keeps one file per proved goal, keyed by the SHA-256 of the Z3 version, the rlimit and the query. An unchanged query is not solved again. Since calls are encoded from contracts, editing a callee's *body* leaves its callers' queries, and so their cache entries, unchanged; editing its *contract* invalidates them. A function that changed in nothing it reaches is not even encoded: `keyed=` in the statistics counts the cached goals found that way, and moving a function by some lines keeps them. Failures are never cached, so a cached run can never hide a failure. `--check-goal-keys` encodes the goals found that way as well and fails any whose query is not the one proved: a check of piac itself, for tests. If an advisory revokes your Z3 ([docs/advisories.md](../../docs/advisories.md)), piac warns and skips the cache: upgrade piac.

A second run of an unchanged file answers from the cache (here on a two-function file):

```text
verify-stats: goals=4 unselected=0 intervals=2 skipped=0 solved=0 cached=2 sliced=0 unsliced=0 threads=2 cost=0 encode_ms=2 solve_ms=4
```

The report itself is the same as a full run, and a cached goal still prints its original method (`[smt]`). Check `cached=` in the statistics to see the cache working; `cost=` counts only what this run solved, and `cached_cost=` (at the end of the line) what the cached goals cost when they were solved.

Use one cache directory per checkout (outside the source tree or in `.gitignore`), and keep it across runs:

```sh
piac --verify --proof-cache="$HOME/.cache/pia-proofs" f.pia
```

## 3. Measure

`--verify-stats` prints one line to stderr:

```text
verify-stats: goals=243 unselected=0 intervals=21 skipped=0 solved=222 cached=0 sliced=0 unsliced=0 threads=1 cost=269094119 encode_ms=947 solve_ms=30213
```

| Field | Meaning |
| --- | --- |
| `goals`, `unselected` | goals in the file, and those `--verify-only` left out (a function it selects nothing in counts once, since its goals are never built) |
| `intervals` | settled by range analysis, without Z3 |
| `solved`, `cached` | sent to Z3, and answered by the proof cache |
| `sliced`, `unsliced` | queries slicing made smaller, and slices solved again in full |
| `threads` | solver threads used |
| `intblast` | nonlinear goals proved by Z3's int-blasting solver (ADR 0066) |
| `cost` | Z3's deterministic resource count over every query: the number to compare between runs |
| `encode_ms`, `solve_ms` | wall time; depends on the machine |

When compiling (`--emit=obj` and the rest) at `-O1` and above, a second line, `verify-stats-probes: probes=N dead=D cost=C`, gives what the reachability probes on `match` arms cost (#685): each arm that tests a variant's tag is asked, on a budget of 20,000, whether it can run, and the `D` that cannot are dropped. They are not goals and `--verify` asks none, so a compile costs a few percent more than `--verify` on code with many matches. A third, `verify-stats-accesses: probes=N disjoint=D loops=L independent=I cost=C`, gives what the access probes cost: each pair of accesses of one buffer, one a store, is asked whether they can touch the same element (#807), and the `D` pairs that cannot get alias scopes; each of `L` loops is asked whether two of its iterations can (#806), and the `I` that cannot are marked parallel for LLVM.

Compare `cost`, not milliseconds, when you judge a change to a proof: it does not depend on load, and varies by only about 1% run to run. `python3 tools/bench/proof_bench.py --piac bazel-bin/tools/piac/piac --baseline tools/bench/baseline.json --out bench.json` runs the whole corpus, and CI fails when the cost of any corpus file grows by more than 10%. When a change makes a file legitimately costlier, such as new goals, record its new cost in the same pull request: `python3 tools/bench/proof_bench.py --piac bazel-bin/tools/piac/piac --passes=parallel --only=lib/Pia/Core/Charconv.pia --write-baseline` updates just that file's entry (cost does not depend on the machine, so the iMac or a cloud session's prebuilt `piac` will do), or `--write-baseline --merge=bench-1.json --merge=bench-2.json --merge=bench-3.json` takes every file from CI's `proof-bench-linux-*` artifacts.

To see where a file's cost comes from goal by goal, `--goal-stats=<file>` writes one line of JSON per goal: the stage that decided it (`intervals`, `presburger`, `generic`, `lean` or `smt`), its cost, and what its query holds. `query.quantifiers` counts the quantifiers by origin: `law` (a theory's axioms), `spec` (a spec function's definition, unfolded into the goal), `contract` (a `forall` written in a contract or invariant) and `data` (the encoder's own, over a buffer). Many `spec` quantifiers in the costly goals mean a lower layer's definitions are leaking into them, which is the case for a theory (the `pia-theories` skill). `python3 tools/bench/goal_survey.py --piac <piac> --only <path>` sums the lines over corpus files.

## 4. Threads

Proving uses one thread per core by default. `--jobs=N` sets it. Lower it only when the machine is shared; results do not change with it, only wall time.

## 5. Slicing: usually leave it alone

Slicing cuts a query down to the goal's cone of influence. It is automatic, and only applied in functions with a buffer of records (one buffer per field), where it can cut cost by orders of magnitude. Elsewhere it usually costs *more*: forcing it on the streams demo raised cost by about 47%.

- `--slice` slices every goal whose slice is smaller. Try it, and keep it only if `cost` falls.
- `--no-slice` always solves the full query, which is the way to check that slicing is not the cause of a surprise.

Slicing never makes a goal fail that would otherwise prove, and a counterexample always comes from the full query.

## 6. Products: int-blasting is automatic

A goal that multiplies two values that are not constants, or divides by one, is first given to Z3's int-blasting solver, which decides it as integer arithmetic instead of building a 68- or 132-bit multiplier ([ADR 0066](../../docs/adr/0066-int-blasting-for-nonlinear-goals.md)). Goals like `a <= b ==> a * c <= b * c` prove in about a second with no lemma and no `@solver` annotation. `intblast=` in `--verify-stats` counts them. If int-blasting cannot prove a goal, the bit-blaster runs as before and gives any counterexample.

- `--no-int-blast` turns the attempt off: use it to compare `cost`, or to rule int-blasting out when a goal surprises you.

## 7. Affine goals: the Presburger stage is automatic

Before Z3, a goal whose arithmetic is linear (sums and products with constants: affine subscripts like `xs.[2 * i + 1]`, whether two views of a buffer overlap, a `spread`'s ownership goals, most bounds and overflow goals in loops) is decided by MLIR's Presburger library, exactly and with no solver cost ([ADR 0020](../../docs/adr/0020-presburger-for-affine-goals.md)). Such goals report `[presburger]`, and `presburger=` in `--verify-stats` counts them. Keeping index arithmetic linear (multiply by constants, not by other variables) keeps goals on this path. A goal it cannot prove goes to Z3 as before, which gives the counterexample.

- `--no-presburger` sends those goals to Z3 instead: use it to compare, or to rule the stage out.
- `--presburger-check` has Z3 solve every goal FPL proves as well and fails one Z3 refutes: a soundness check for the stage, slower, for tests.

## In the REPL

A cell that adds functions checks only what it uses, but a `:redef` or a new type re-verifies the whole environment, so keep sessions small: `:reset` between unrelated investigations, and `:load` only the files you need. `--timeout-ms=N` sets the solver's limit per obligation. When a session's subject is settled, move it to a file and use the flags above.

## Checklist

1. `--verify-only=<the function you changed>` while iterating.
2. `--proof-cache=<dir>` on every run.
3. `--verify-stats` when something feels slow, and compare `cost`.
4. A full `piac --verify` (no `--verify-only`) before you finish.
