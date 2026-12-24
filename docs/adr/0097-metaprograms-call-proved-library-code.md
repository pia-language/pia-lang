# 97. Metaprograms call proved, compiled library code, run through ORC in a per-expansion arena

Date: 2026-11-30

Status: Accepted (2026-11-30, with Dean's answers to both questions, recorded at the end). Compile-time calls and their use in `Pia.Test.Gen` merged by 2026-12-02 ([#727](https://github.com/pia-language/pia-lang/pull/727), [#765](https://github.com/pia-language/pia-lang/pull/765), [#800](https://github.com/pia-language/pia-lang/pull/800)).

Note ([ADR 0118](0118-versioning-and-a-roadmap-without-version-numbers.md), 2026-12-06): the release this ADR calls 0.1.1 is 0.2.0, and a step outside 0.2.0's [cut](../roadmap.md#020-the-cut) goes to the next minor release. Where it names a later release, read the [roadmap](../roadmap.md)'s milestones.

Builds on [ADR 0007](0007-metaprogramming-fixed-point-expansion.md) (metaprograms, expanded to a fixed point), [ADR 0035](0035-substitution-failure-and-total-constraints.md) (total metaprograms), [ADR 0026](0026-memory-manager.md) and [ADR 0041](0041-allocator-semantics-as-a-theory.md) (explicit, fallible allocators), [ADR 0031](0031-verified-repl-and-live-environment.md) (the REPL, which already runs compiled cells through ORC), [ADR 0062](0062-cost-bounds-in-contracts.md) (cost bounds) and [ADR 0092](0092-maps-and-sets.md) (maps and sets).

## Context

Metaprograms run in a tree-walking interpreter (`src/meta/Interpreter.cpp`) over meta values: syntax, integers, strings, booleans, closures and immutable lists. Each run has a budget of 1,000,000 steps, which is how expansion is guaranteed to stop.

The test generators of [ADR 0093](0093-theory-case-spaces-covering-arrays-and-sampling.md) showed the limit. A greedy t-wise covering array written as a metaprogram ran out of steps at five parameters with four values each, because the only collection is a list: `concat` copies it, and membership is a linear `filter`. ADR 0093 proposed `cover` and `sample` as C++ interpreter builtins. That works, but each heavy algorithm then needs its own builtin, written in C++ and not proved, which goes against the rule that new operations are Pia ([#487](https://github.com/pia-language/pia-lang/issues/487)).

Dean asked on 2026-11-30 why metaprograms would be slow, whether they could be JIT-compiled with ORC, and then whether making `Pia.Mem` work in a metaprogram would give it everything a library needs. It would, if a metaprogram can call ordinary Pia: `Pia.Mem`'s `vec`, ADR 0092's B-tree sets and maps, and any proved library function, which then gives `Pia.Test.Gen` hashed and ordered collections written and proved in Pia. Dean agreed to this direction the same day.

Two ways get there:

1. **Extend the interpreter to run all of Pia**: records, buffers, mutation, allocators, loops. It is a second implementation of the language's semantics, and it stays a tree-walker.
2. **Compile the library code a metaprogram calls, and call it.** piac already compiles proved Pia to native code, and the REPL already runs compiled cells in-process through LLVM's ORC JIT (`src/repl/Session.cpp`). A metaprogram's calls of ordinary functions go to the same compiled code a program would run.

This ADR takes the second.

## Decision

### 1. A metaprogram may call a proved, ordinary function

A `let meta` body may call an ordinary (non-meta) function that piac can compile and has proved, and every function it reaches is the same. These are **compile-time calls**. The arguments are converted from meta values, the function runs compiled, and its result is converted back.

- **What crosses.** Integers of any Pia integer type (from the interpreter's 128-bit integers, checked against the parameter's range), `bool`, strings as `[u8]` slices, arrays and slices of these, and records of these. Syntax, closures and types do not cross, and no pointer, buffer or allocator handle comes back: a result is copied out into meta values before the call returns. A call with an argument that does not fit its parameter's type is an expansion error at the call.
- **Proved only** (Dean, 2026-11-30). The function and everything it calls must be proved in the current build, or come from an interface whose certificate says so ([ADR 0024](0024-published-proof-certificates.md)). An `extern`, a trusted `assume`, a `@trusted` lowering or a goal accepted with `--allow-unproved` makes a function unusable at compile time, and the error names the first such fact. So expansion never runs code the proof does not vouch for, and two machines expand a program the same way.
- **Its preconditions are checked.** The call's `requires` is checked on the converted arguments before the call: a compile-time call is code running on values the verifier has not seen, as a run case is ([ADR 0093](0093-theory-case-spaces-covering-arrays-and-sampling.md), section 1).

### 2. It terminates, within a bound its proof gives

The step budget cannot see inside compiled code, so totality and cost come from proofs instead (Dean, 2026-11-30):

- Every loop and recursion in a compile-time function has a proved `decreases` measure, as [ADR 0035](0035-substitution-failure-and-total-constraints.md) asks of total metaprograms.
- Every function a metaprogram calls carries a cost bound ([ADR 0062](0062-cost-bounds-in-contracts.md)), stated or inferred, and so does everything it calls. Before the call, the bound at the call's arguments is evaluated and charged to the metaprogram's step budget, so a run that would exceed the budget fails at the call, with the bound, and nothing runs. A function with no bound is not callable at compile time, and the error names it.

So expansion keeps one budget, counted in steps, and needs no wall-clock limit. The library functions metaprograms use first, `Pia.Mem`'s `vec` and ADR 0092's sets and maps, need cost bounds before they can be called, which ADR 0062's step 3 ([#633](https://github.com/pia-language/pia-lang/pull/633)) starts for `Pia.Core.Algo`.

A metaprogram that makes compile-time calls stays total in the sense of ADR 0035, so it may be used in a type, a `where` predicate, a theory builder or a tactic.

### 3. Memory: one arena per expansion

Each top-level expansion (a derive, a top-level call, a theory builder) gets a fresh arena allocator from `Pia.Mem`, of 256 MiB by default (`--meta-memory=MiB`). Compile-time calls that allocate take it as their allocator, through the `Allocator` concept, as any caller would pass one. Allocation can fail, as it can at run time ([ADR 0026](0026-memory-manager.md)); a failure the function propagates becomes an expansion error at the call. The arena is freed when the expansion returns, and since nothing allocated crosses back (section 1), nothing outlives it.

### 4. Compiling and caching

- piac compiles a compile-time function, and its callees, the first time a metaprogram calls it, through the same pipeline as `--emit=obj` for the host, and loads the object into an ORC `LLJIT` owned by the expansion session. The REPL's JIT setup (`src/repl/Session.cpp`) is the model, and the two share it.
- Library functions from imported interfaces are linked from their compiled objects when the build has them (`pia_library` outputs) and compiled from their interface's bodies otherwise.
- Compiled code is cached by the hash of its source and the compiler version, beside the proof cache ([ADR 0032](0032-parallel-sliced-cached-proving.md)), so an incremental build does not compile it again.
- The order of proving changes: a function a metaprogram calls must be proved before the expansion that calls it. piac proves those functions first, in a pre-pass over the items they reach.

### 5. Builds without LLVM

The front end also builds with `-DPIA_NO_MLIR`, which has no code generator and no JIT. There, a metaprogram that makes a compile-time call fails with "this needs piac built with MLIR" at the call. The language server, which is built that way, reports the same and does not expand those calls. An interpreter for ordinary Pia is not part of this decision: it would be a second semantics to keep in step with the compiler's.

### 6. What it replaces

- ADR 0093's `cover` and `sample` (its question 3) are written in Pia in `Pia.Test.Gen` as ordinary proved functions over ADR 0092's sets and maps, and called from the generators. They need no new interpreter builtins. `hash` is an ordinary function too.
- The list builtins of ADR 0056, step 1 (`nth`, `zip`, `product` and the rest) stay, since they work on syntax, which does not cross.
- Theory builders (`machine`) and derives may move their heavy parts to compile-time calls where profiles show it helps.

### 7. Measuring first

`piac --meta-stats` prints, for each metaprogram, the number of runs, steps, compile-time calls, time interpreting, time in compiled code and time compiling. It lands with step 1, so the effect of each step is measured, and a JIT for the meta-language itself (compiling metaprograms, not the library code they call) is left to a later ADR, if a profile shows the interpreter's own steps dominate once collections are compiled.

## Implementation steps

Each is one issue labelled `release: 0.1.1` and P1, and one PR with tests, docs and skills.

1. **`--meta-stats`**, and the profile of today's generators, derives and theory builders.
2. **Compile-time calls of integer and `bool` functions**: the proved-only, `decreases` and cost-bound checks, the precondition check, the bound charged to the step budget, ORC loading shared with the REPL, and the `PIA_NO_MLIR` error. Tests in `tests/meta`.
3. **Slices, arrays and records across the boundary, and the per-expansion arena** with `--meta-memory`, so `Pia.Mem`'s `vec` works at compile time.
4. **Cost bounds on `Pia.Mem`'s `vec` and ADR 0092's sets and maps**, so generators can call them, and the compiled-code cache.
5. **`cover`, `sample` and `hash` in `Pia.Test.Gen`** on ADR 0092's sets once they land, replacing ADR 0093's builtins (ADR 0093, step 3).

*As built (step 5):* `cover`, `sample` and `hash` keep their state in the arena, not ADR 0092's sets, so step 4 was not needed first. A module's exported metaprogram calls the module's ordinary functions: the interface lists the ones it calls, and its artifact carries their definitions, with the module's functions they reach, as `@comptime` items, which an importer compiles but does not prove again, as it does not prove any import's body. A fixed-size array `[t; n]` now comes back to a metaprogram as a list, and the meta builtin `test_seed ()` gives `piac --seed=N`'s `N`.

## Consequences

- Metaprograms get the standard library's data structures at native speed, written and proved once, and each heavy generator needs no C++ builtin.
- Expansion can run compiled code, but only code that is proved, terminates by its proof, and keeps no memory past the expansion, so expansion stays deterministic and total.
- Expansion now depends on proofs of the functions it calls, which moves some proving earlier in the build.
- The JIT is shared with the REPL, so improvements to one help the other.
- Builds without LLVM cannot expand compile-time calls.

## Questions for Dean

1. **Unproved code at compile time.** Refuse any compile-time call that reaches an `extern` or a trusted fact, or allow trusted code in a file marked `@trusted`?
2. **Bounding a call.** A wall-clock limit per expansion for functions without a cost bound, or require a cost bound on every function a metaprogram calls?

## Answers (Dean, 2026-11-30)

1. Refuse it: a compile-time call reaches only proved code (section 1).
2. Require a cost bound: every function a metaprogram calls has one, charged to the step budget before the call, and there is no wall-clock limit (section 2).

## Prior art

- C++ `constexpr` and `consteval`, and Zig's `comptime`: ordinary functions run at compile time, by an interpreter in the compiler.
- Lean 4, which compiles definitions and runs them natively when elaborating and in tactics.
- Template Haskell and Rust's procedural macros, which run compiled code during compilation, without proofs of termination.
- Terra and Racket, where a compiler stage calls compiled code of the language being compiled.
