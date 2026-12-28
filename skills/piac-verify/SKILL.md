---
name: piac-verify
description: Prove Pia files with `piac --verify`, read its goal report and counterexamples, accept unproved goals narrowly, and compile only proved code. Use when checking or building a .pia or .pia.md file from the command line or in CI.
---

# Proving files with `piac`

`piac` is the Pia compiler. It proves every *goal* (proof obligation) in a file before it generates code, and generates nothing if a goal fails. `--verify` stops after the proof and prints a report.

```sh
bazel build //tools/piac
piac=bazel-bin/tools/piac/piac
```

## The report

<!-- example: limits.pia -->
<!-- expect: fail -->
```ocaml
let inc (x : u8) : u8
  requires x < 255
  ensures result = x + 1
= x + 1

let twice (x : u8) : u8 = inc (inc x)
```

```console
$ piac --verify limits.pia
limits.pia:4:5: proved: '+' does not overflow u8 [presburger]
limits.pia:3:3: proved: the postcondition holds [presburger]
limits.pia:6:32: failed: the precondition of 'inc' holds
  counterexample: x = 255
limits.pia:6:27: failed: the precondition of 'inc' holds
  counterexample: x = 254
2 proved, 2 failed, 0 skipped
limits.pia:2:3: warning: this precondition only bounds 'x' by constants; say it in the type instead, (x : int{0..254}), so the fact travels with the value and intervals can use it [range_requires]
    requires x < 255
    ^
  fix: Move the bound into the type: (x : int{0..254})
```

- One line per goal: `file:line:col: status: claim [method]`. The method is `intervals` (range analysis, cheap), `presburger` (MLIR's Presburger library, exact on linear integer goals such as affine subscripts and overlapping views, no solver cost) or `smt` (Z3).
- **proved** holds for every input. **failed** has an input that breaks it, the counterexample, when Z3 found one. **skipped** means this verifier cannot decide it yet, for example a `while` loop or recursion with no `decreases`.
- `warning: ... [name]` lines on stderr are lints (docs/idioms.md, ADR 0037): opinions about a better way to say the same thing, never errors. `@allow(name)` on a function's return annotation, or `--no-lint=name`, turns one off.
- The last line counts them. The exit status is 0 if nothing failed and nothing was skipped without being accepted, 1 otherwise, and 2 for a usage error.

## Reading a counterexample

A counterexample is one assignment to the function's inputs that makes the claim false:

- parameters by name, `len xs` for a slice's length, `p.r` for a record field;
- `result` for the exact value an overflowing operation would have produced;
- `index` and `length` for an out-of-bounds index;
- `amount` for a shift;
- for a failed `forall`, its bound variable first (`z = 0`), then each call in its body on that value, by its source text (`holds a z = true, holds b z = false`): the key or index that breaks the claim;
- `and 825 fields only opaque functions read`: in a query with more than 16 fields, those that only opaque specs relate to anything, such as a container's allocator fields, counted rather than listed. Their values explain nothing; read the calls on the witness instead.

Z3 returns whichever model it finds first, so the values often look arbitrary or huge. Do not read meaning into the particular numbers. Ask instead what *class* of input they belong to: here `x = 254` passes the inner call, which returns 255, which breaks the outer call. The values can also differ between Z3 versions, so never assert on them in your own tests unless the docs tests pin the same Z3.

Each goal is proved from the function's own contracts and the callee's *contracts*, never the callee's body. A failure at a call (`the precondition of 'inc' holds`) is fixed either at the caller (a `requires` on `twice`, or a guard) or by weakening the callee's `requires`.

## Accepting what cannot be proved yet

A failed goal can never be accepted. A skipped one can, narrowly:

| Flag | Accepts |
| --- | --- |
| `--allow-unproved=drain` | every unproved goal in function `drain` |
| `--allow-unproved=f.pia:30` | the unproved goals on line 30 |
| `--allow-unproved=f.pia:30:37` | the one at line 30, column 37 |

The flag repeats. Accepted goals still print as warnings, and a flag that accepts nothing is reported, so stale ones show up. Each accepted goal is a trusted item: `--trust-report` lists it, and the object's certificate flags the module `allowed_unproved`, which `pia-cert check --require-proved` refuses. Prefer adding a `decreases` measure to accepting a termination goal.

## Other modes

| Command | What it does |
| --- | --- |
| `piac --verify f.pia` | prove and report |
| `piac --emit=obj -o f.o f.pia` | prove, then compile to an arm64 object file |
| `piac --emit=asm f.pia` | prove, then print assembly (also `--emit=llvm`, `--emit=core`) |
| `piac --emit=mlir f.pia` | print the Pia dialects; with `--verify`, proved ops are marked `pia.proved` |
| `piac --dump-smt f.pia` | prove, printing each SMT query sent to Z3 |
| `piac --dump-ast f.pia`, `--dump-expanded` | the syntax tree, before or after metaprograms run |
| `piac --test --test-link=f.c f.pia` | prove, then compile the file with a caller per generated run case (an `extern`'s rows, an imported function's rows, each `G.examples` row) and check each `ensures` at run time, clause by clause, on what the code returned; `--test-link` takes the C or objects that define the externs and the imported modules' objects; `--run-proved` also runs the rows of the file's proved functions; `--harness=h.c --test-object=t.o` writes the C harness and the object instead of running them (the `pia_test` Bazel rule does this); `--dump-cases` lists each case's inputs; `--seed=N` (with `--verify` too) mixes N into the seed of `G.fill_sampled` and `G.ints`, to draw other rows, and each sampled case reports its seed; `--runs=N` sets how many random rows each property (`G.check f`) must hold on, 100 by default: a property proved with nothing trusted is not run, one resting on an `extern` is, and one the solver gave up on is run and reported `unproved: ... held in N runs`, still exit 1; a row that breaks a property is made smaller first (`--shrink-budget=N` replays, 500 by default) and reported with a `call:` line to paste into the REPL; `--cases=DIR` writes it to `DIR/<file>.cases.pia` as a plain call, `middle 1 4294967295` (or `Pia.Test.Gen.replay f size [choices]` when the value has no literal), and checks every row of that file on later runs, so commit the file and add rows by hand (`cases = "..."` on the `pia_test` rule); `@test` before an item keeps it only in test mode. A clause may call spec functions with bodies, quantify between bounds and use `old`; it is exact in 128 bits. A theory's functions run as its `@reference` model. One with a `real`, an unbounded quantifier or an abstract function without such a model is left out, and one that overflows, reads out of bounds or takes over 2^26 steps decides nothing: the report says so. Write a case by hand as `let lemma c1 (n : u8) (r : u32) : unit @case(run, f, 1) requires n = 7 ensures r = spec_f n = ()`, whose last parameter is what `f` returned |
| `piac --test --test-link=m.bc f.pia` | prove, then run each function marked `@anyorder` (`let f () : bool @anyorder`) in every order its threads could take, linked with the bitcode of the modules it uses (without the flag, `<Module>.bc` beside their interfaces, as a download has it; `pia-lsp` runs it that way); a failure prints the order. `--max-orders=<n>` bounds the search; `--anyorder=f.bc` only writes the bitcode, for `piac --every-order` |
| `piac --every-order --calls=M.f,M.g f.bc m.bc` | the reads, writes and results of each different call of `M.f` and `M.g` in every order, as a Lean list, to compare with the steps that a proof in Lean is about (`pia_calls` in Bazel) |
| `piac --test --evidence=f.evidence f.pia` | the same, and when nothing fails write which functions over C the walks called, how often, and the seed, target and hash of the C; `piac --verify --trust-report --evidence=f.evidence f.pia` reads it back beside each function that rests on C (skill `piac-build`) |
| `piac --check f.pia` | parse only |
| `piac --emit=lean f.pia -o Statements.lean` | the statements of the lemmas proved in Lean (`= by lean T`), as Lean 4; `--verify --lean-receipt=<file>` reads the receipts that prove them (the `pia-lean` skill) |

A `.pia.md` file is literate: only its ` ```pia ` blocks are code, and the file name alone switches that on.

Codegen options: `--target=<triple>`, `--cpu=<name>` (default arm64 macOS, `apple-m1`) and `-O0` to `-O3`. Each Pia function becomes a C function of the same name.

## Solver limits

Whether a goal is proved must not depend on how busy the machine is, so the deterministic resource limit decides: `--solver-rlimit=N` (default 1200000000). `--solver-timeout=ms` (default 600000) is only a safety net. Raise the rlimit for a goal that runs out; never lower the timeout to make a run faster, since that turns proofs into failures that depend on load. Bazel's `pia_object` rule uses the same defaults.

For large files, see the `pia-fast-proofs` skill: `--jobs`, `--verify-only`, `--proof-cache`, `--verify-stats` and slicing.

## When a proved object is refused later

A proof is only as sound as the piac and Z3 that found it. When one of them turns out to have a soundness bug, an advisory (`security/advisories/`, [docs/advisories.md](../../docs/advisories.md)) names the affected versions, and `pia-cert check` refuses every object they proved, even though `piac --verify` passed at the time. The fix is to prove and compile the module again with the fixed piac: the refusal names the version. `piac --version` says which piac and Z3 you have, and ends with a `revoked by <id>` line for each advisory against them (`--advisories=<dir>` adds a newer set); a revoked toolchain also warns on every run. Do not reach for `--accept-advisory` to get a build through; it is for a module whose proofs someone has checked another way, and it shows up as a trusted item.
