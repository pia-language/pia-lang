# 90. Pia.Linalg is a theory of shape-generic ops, written by metaprograms and proved once for every shape

Date: 2026-11-30

Status: Accepted (Dean set the approach on 2026-11-30, quoted below). Steps 1 and 2 merged the same day ([#648](https://github.com/pia-language/pia-lang/pull/648)); `generic_op`, the metaprogram of step 4, is still to come.

Amends [ADR 0065](0065-lowerings-written-in-pia.md), section 5 and step 4, and builds on [ADR 0036](0036-library-theories.md) (theories), [ADR 0063](0063-opaque-spec-functions.md) (opaque spec functions), [ADR 0074](0074-library-types-tensors.md) (library types) and [ADR 0088](0088-theories-cross-module-boundaries.md) (theories across modules).

## Context

ADR 0065 step 3 (PR #630) proves a lowering to `linalg` against its function's contract. Each op's meaning is written as Pia: a scalar body spec function, a fold over the reduction dimension, and a `forall` over the parallel dimensions. When the contract names a spec function with the fold's parameters, a lemma proved by induction says the fold equals it. Both are then opaque in the goal, so the ops compose as atoms. Version 1 needs static extents and whole static buffers.

ADR 0065 section 5 planned `Pia.Linalg` as declarations written by a C++ tool that links MLIR and generalises each named op. Asked how shape-generic ops such as `matmul` should be proved, Dean answered (2026-11-30):

> Can we not use theories for the Linalg proofs that are generic and metaprogram driven? In fact I think this is the perfect use case for encoding intent of the shape-generic ops using the features of the language today

There are two alternatives, and neither fits. Proving each shape in each caller's build would repeat the same proof for every new shape. A C++ generator would put the ops' meaning in a tool outside the language, where no proof checks it. Pia already has everything this needs:
- theories, with abstract functions, axioms and a model that proves them;
- opaque spec functions, revealed only where a lemma needs them;
- metaprograms that build declarations and theories (`machine` in the prelude, ADR 0036 step 5);
- shapes as values in types (ADR 0074).

## Decision

### 1. One theory, `Linalg`, states what a `linalg.generic` computes, for any shape

The theory's abstract functions are the pieces of a generic op's meaning. Its axioms are the facts a proof over symbolic shapes needs:
- **An index function per indexing-map form** (`at2 i j n = i * n + j`). It is opaque, with axioms that bound it (`i < m && j < n ==> at2 i j n < m * n`) and keep distinct indices distinct. The goals then never multiply symbolic extents, which is what timed out in ADR 0065's prototype ("symbolic shapes time out on nonlinear index goals").
- **A fold over one reduction dimension** (`sum k`, the fold of a scalar body over `0 .. k`). It has its two defining axioms (`k = 0` and `k + 1`) and no definition the solver could unfold.

The model defines each function in Pia. It proves the bounds with integer facts once, and the fold's axioms by unfolding a recursive spec function at fuel 1. So the theory is modelled, not trusted, and adds nothing to any trust report (ADR 0088, section 2).

### 2. A metaprogram writes each op from its intent

`let meta generic_op` takes an op's intent as Pia values:
- its name;
- its operands, each a buffer parameter with a shape of named extents (`a : [m; k]`);
- its indexing maps, as index expressions over the loop dimensions;
- which dimensions are reductions;
- its scalar body, as a Pia expression with wrapping or exact arithmetic.

It returns four things:
- the **spec functions** of the op's meaning, built from the theory's functions (`matmul_cell a b init i j k`);
- the **function** over a library type of ADR 0074 (`grid t s r`, shapes in the type). Its contract is the meaning: under `requires` for the shapes, it states the value of every output element as a `forall` over the parallel dimensions;
- the **Pia body**: loops that compute the meaning, and the specification and fallback (`--lower=off`, the REPL);
- the **`@lower` text** of the named op, with the shapes spliced as `$s`.

`Pia.Linalg` is then one line per op, so the intent of each op is written once, in Pia, and read by the compiler, the prover and the reader:

<!-- untested: a sketch of the surface this ADR designs -->
```ocaml
generic_op "matmul" [a : [m; k]; b : [k; n]] [c : [m; n]]
  (maps [(i, j, p) -> (i, p); (i, j, p) -> (p, j); (i, j, p) -> (i, j)])
  (reduce [p]) (fun x y acc -> acc + x * y) "linalg.matmul"
```

This replaces section 5's C++ tool. A generator bug still fails a proof rather than ship a wrong contract: the body is proved against the contract, and the lowering is proved against it too (section 3).

### 3. Each op is proved once, in the library, for every shape

The body's proof and the lowering's refinement goal are both over symbolic extents, and both use only the theory:
- **The body.** The loops' invariants are the meaning over the rows and columns done so far, as `Pia.Float.Matvec` does today with an opaque `row_ok` per row. Each step uses the fold's `k + 1` axiom.
- **The lowering.** ADR 0065 step 3 gains dynamic extents. The meaning of `linalg.generic` on `memref<?x?xi8>` takes its extents from the shape in the parameter's type, and writes its indices with the theory's index functions instead of `i * n + j`. Its fold is the theory's fold, so it needs no `same` lemma: the op's meaning and the contract name the same function.

A caller proves from the contract, as from any function. It never re-proves the op for its own shapes, and never unfolds the fold.

### 4. A user's own op works the same way

A kernel author writes `generic_op` for an op `Pia.Linalg` does not have, and gets the theory-backed contract, body and lowering proved, exactly as for a library op. A hand-written `linalg.generic` lowering with static extents keeps working as in step 3.

## Steps

1. **Prototype in the REPL.** `Linalg` with `at2` and `sum`, its model, `matmul` over slices of symbolic `m`, `k` and `n`, written by hand, with its body proved. Measure proof time against the static 4x4 case (5 s).
2. **The theory and `matmul`, `add` and `fill` by hand** in `lib/Pia/Linalg.pia`, over buffers with their extents as arguments, with bodies proved; the same ops over `grid t s r` (ADR 0074) call them, with lowerings trusted (see Step 2 as built).
   - **Step 2b: shape-generic functions proved once and exported.** A function over `grid t [m; k] r` is proved with `m` and `k` as symbolic `usize` values, as ADR 0043 proves a type-generic function over sorts, and an interface can list it. `Pia.Linalg` then exports `matmul`, `plus` and `fill` over `grid`.
3. **Dynamic extents in ADR 0065's meanings.** Extents come from the shape in the type, indices from the theory's functions, and the fold is the theory's. The three ops' lowerings are then proved.
4. **`generic_op`**, the metaprogram. The three ops are rewritten as one line each, and must prove exactly as the hand-written ones did.
5. **More ops:** `batch_matmul`, `matvec`, `conv_2d_nhwc_hwcf`, the poolings, then float ops under ADR 0038's tolerance contracts.

## Notes from the prototype (step 1)

On 2026-11-30, a `matmul` over slices with symbolic `m`, `k` and `n` proved in 8.8 s: 63 goals, 0 failed. Its body is the usual three loops, and its contract states every cell of `c` (`/mnt/project-files/linalg/matmul_symbolic_prototype.pia`). The vocabulary that made it fast:

- **`fits m n`**: `int m * int n <= max usize`. It is opaque, so the product appears in no goal.
- **`size m n`** and **`at2 i j m n`**: the element count and the row-major index, `m * n` and `i * n + j`. Both are opaque. `at2`'s `ensures` says `result < size m n`, so a spec function's body may index with it.
- **Two lemmas, proved by revealing.** `at2_inj` says distinct cells have distinct indices; it is quantifier-free and proves in 0.6 s. `index` is the function code calls, and its `ensures` says it equals `at2`.
- **`at2_others`.** Its `ensures` is a `forall`: no other cell has the index of cell (i, j). Proving that `forall` directly by revealing `at2` timed out after more than 3 minutes. A ghost loop in the lemma's body, which calls `at2_inj` once per cell, proves it in a second.
- **`cell`**: the fold, an opaque recursive spec function, used through `cell_zero` and `cell_step`, as in tests/codegen/lower_proved.pia.

Two attempts at a `let theory` with a model did not work:
- **A theory of the index over `usize`**: its model's obligation for the bounds axiom timed out after more than 100 s. It mixes `int` conversions with machine multiplication, wrapping or guarded.
- **The same theory over `int`**: it proves in 0.1 s, but an `int` cannot index a slice, so code cannot use it.

So version 1's "theory" is a module of opaque spec functions with lemmas proved by revealing them. They give the same guarantee as a modelled theory: every fact is proved, and nothing is trusted. A `let theory` remains the way to state these facts once the language can relate an `int` index to a slice's. Two smaller findings:
- In a spec function's body, `&&` did not guard a later call's precondition: `fits m k && len a = size m k` failed `size`'s precondition until it was written as an `if`.
- A wrong `+` without `@overflow(wrap)` was reported as a failure, as it should be.

## Step 2 as built

`lib/Pia/Linalg.pia` has `matmul`, `plus` (`add` is a builtin) and `fill`, over row-major buffers with their extents as arguments, and the prototype's vocabulary: `fits`, `size`, `at2`, `index`, the fold `cell`, and the lemmas that reveal them. The module proves 130 goals in 7.8 s, with nothing trusted. An importer that multiplies a 64 x 128 by a 128 x 32 matrix proves its call in 0.2 s (`tests/std/linalg_use.pia`): it calls `size_of`, which turns its buffers' lengths into `fits` and `size`, and never sees a product of extents.

The ops over `grid t s r` are not in the module yet. Two things stop them:
- **A function generic over a shape is proved per instance.** A type holds each extent as a literal, so `grid i8 [m; k] r` exists only for known `m` and `k`. ADR 0043's generic proof covers type parameters, not value parameters (`checkDefinition` returns at once for them). Each instance is checked and proved on its own, like a C++ template, and a shape-generic function that nothing instantiates is not checked at all: a wrong `matmul` over grids reported 0 failed until a caller used it.
- **An interface cannot list one.** Its signature names `m`, and the interface reports that a value argument must be a literal.

So the grid ops are written in `tests/std/linalg_grid.pia` for now. Each calls the op proved once in `Pia.Linalg`, so an instance proves only the call's precondition, from its literal shape. Its trusted `@lower` is the named `linalg` op on a memref of the instance's shape: `matmul<64, 32, 128>` lowers to `linalg.fill` and `linalg.matmul` on `memref<64x128xi8>`, `memref<128x32xi8>` and `memref<64x32xi32>`. The three instances prove in 0.6 s. Step 2b moves them into the module.

## Consequences

- One proof per op covers every shape. A program's build proves only its own calls against the contracts.
- No C++ generator, and no MLIR-linked tool, holds the ops' meaning. The meaning is Pia, written once per op, and every piece of it is proved: the theory by its model, the body against the contract, and the lowering against the meaning.
- The theory's index functions and fold become the vocabulary for shape-generic kernels in other libraries, such as `Pia.Tensor`, `Pia.Llm` and the GPU kernels of ADR 0068.
- Writing `generic_op` needs metaprograms that build typed declarations from values. They exist (`machine`), but this is their largest use so far. If the metaprogram API is missing a piece, step 4 adds it.
- Static-extent lowerings from step 3 stay as they are: a `same` lemma relates their fold to the user's spec.
