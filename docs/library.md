# The standard library today

This page lists every module of Pia's standard library as it is built, in [`lib/Pia`](../lib/Pia/). Each module is written in Pia and proved: what its contracts promise holds for every input, so a caller proves its own code from those contracts alone. [The standard library and its core](stdlib.md) is the design the library follows, and [The C++23 standard library in Pia](cpp-std.md) maps each C++ header to the module that covers it.

A program uses a module through an interface it names, `import Pia.Core.Order.Compare` ([getting started](getting-started.md), [ADR 0039](adr/0039-module-and-interface-syntax.md)). In Bazel, each module is a `pia_library` target in [`lib/Pia/BUILD.bazel`](../lib/Pia/BUILD.bazel).

`tools/docs/check.py` fails a pull request that adds a module without a line here.

## Core

The vocabulary types, concepts and algorithms that everything else is built from ([ADR 0040](adr/0040-cpp23-standard-library-in-pia.md)).

| Module | What it gives |
| --- | --- |
| [`Pia.Core.Order`](../lib/Pia/Core/Order.pia) | The concepts `Eq` and `Ord` with their laws, whose `same` and `less` each instance bounds on its own, so a container states its cost through `cost of same` ([ADR 0128](adr/0128-dependent-types-checked-by-z3.md), rung A), and `min`, `max`, `clamp`, `swap`, `exchange` and `lexicographical_compare` over them: C++'s `<compare>` and `<concepts>` |
| [`Pia.Core.Option`](../lib/Pia/Core/Option.pia) | `option t`, `None` or `Some` of a `t`, and the functions over it: C++'s `<optional>` |
| [`Pia.Core.Result`](../lib/Pia/Core/Result.pia) | What C++23's `std::expected` has on top of the language's own `result t e` |
| [`Pia.Core.Int`](../lib/Pia/Core/Int.pia) | `gcd`, `midpoint`, `abs`, `div` and saturating arithmetic for `u8` to `i64`, with C++'s undefined cases ruled out by preconditions |
| [`Pia.Core.Bit`](../lib/Pia/Core/Bit.pia) | The rest of C++23's `<bit>`, beside the builtins `clz`, `ctz`, `popcount`, `bswap`, `rotl` and `rotr` |
| [`Pia.Core.Hash`](../lib/Pia/Core/Hash.pia) | The concept `Hash`, an `Eq` whose `hash` agrees with it, its instances, and `@derive(hash)` |
| [`Pia.Core.Ratio`](../lib/Pia/Core/Ratio.pia) | C++'s `<ratio>`, as metaprograms over exact integers |
| [`Pia.Core.Ascii`](../lib/Pia/Core/Ascii.pia) | C++'s `<cctype>` for ASCII bytes, each classifier exact |
| [`Pia.Core.Utf8`](../lib/Pia/Core/Utf8.pia) | UTF-8 decoding, encoding and validity, with both round trips proved |
| [`Pia.Core.Charconv`](../lib/Pia/Core/Charconv.pia) | `from_chars` and `to_chars` for integers in bases 2 to 36, with the round trip proved |
| [`Pia.Core.Digits`](../lib/Pia/Core/Digits.pia) | The facts about digit strings that formatting and parsing proofs need, as lemmas |
| [`Pia.Range`](../lib/Pia/Range.pia) | The records a pipeline becomes when it escapes: `range_view c k` (`src`, held by loan, `lo`, `hi`), `filter_view v f` (`inner`, `pred`), `map_view v g` (`inner`, `func`), `take_view v` and `drop_view v` (`inner`, `n`), `take_while_view v f` (`inner`, `pred`) `enumerate_view v` (`inner`, `i`, the next entry's position) and `zip_view v w` (`inner`, `other`); IRGen builds them and expands them back into the walk written in place ([ADR 0105](adr/0105-ranges-walks-and-set-operators.md)). Interface `Laws`: the `View v e` concept, a view that is its own cursor (`more`, `item`, `step`, `left`) with its model `rest` as `rest_len x` and `rest_at x i`; the spec helpers `prefix_len`, `suffix_len`, `suffix_at`, `each`, `kept`, `pick` and `lead` with their lemmas; View instances for `filter_view`, `map_view`, `take_view`, `drop_view` and `take_while_view` over any inner View, and `zip_view` over two (entries `(e, f)`, rest as long as the shorter), each with its law proved once (`rest (filter p v) = keep p (rest v)` and so on); `range_view c k` as a View over any container meeting `Walk c k u e` (the walk protocol over a key range, `span`, `entry` and `after`); and `count_view`, `every_view` and `any_view`, proved once over View (`count_view x = rest_len x`) |
| [`Pia.Fn`](../lib/Pia/Fn.pia) | Laws of function arguments, such as `strict_weak_order` and `sorted`, that a higher-order function states as preconditions ([ADR 0044](adr/0044-function-values-and-lambdas.md)) |
| [`Pia.Leak`](../lib/Pia/Leak.pia) | `secret t`, a `bool` or unsigned integer whose value code of other modules cannot read ([ADR 0104](adr/0104-hardware-attacks-are-theories.md)), so none branches on it, indexes by it or divides by it; contracts read it as `s.raw`. `hide x` makes one. `&`, `\|`, `^`, `<<`, `>>`, `+`, `-` and `*` work on two of them, or on one and a public shift amount, with overflow a goal; `wrapping_add`, `wrapping_sub`, `wrapping_mul` and `wrapping_shl` wrap; `rotate_left`, `rotate_right` and `flip`; `to_u8` to `to_u64` change the width; `same` and `less` give a `secret bool`; `select c a b` chooses with a mask and no branch, which piac checks in the machine code; `same_bytes a b` compares two buffers and reads all of both. `reveal s` and `reveal_all b` make a value or a buffer public, and the function that calls one says what it lets out in a `tells` clause, which is proved ([what a reveal tells](hardware-attacks.md#what-a-reveal-tells)) and which the trust report lists; `hide_all b` reads a public buffer as secrets. Code that holds one clears its registers and stack before it returns ([erasure](hardware-attacks.md#erasure)), but has no protection against Spectre yet ([speculation](hardware-attacks.md#speculation)) |
| [`Pia.Simd`](../lib/Pia/Simd.pia) | `simd t k`, a vector of `k` lanes whose widths depend on the target (`supports t k`, `natural t`), and its ops `splat`, `lane`, `with_lane`, `load`, `store`, `plus`, `minus`, `times`, `over`, `fma`, `min`, `max` and `sum`, and on integer lanes `wrap_plus`, `wrap_minus` and `wrap_times`, each proved on its lanes, with each float lane's rounding error against real arithmetic (`rounded`, `fused`), and lowered to MLIR `vector` by a trusted `@lower` ([ADR 0087](adr/0087-simd-vectors-as-a-library-type.md)) |
| [`Pia.Math.Cost`](../lib/Pia/Math/Cost.pia) | `sadd`, a sum that saturates at the largest `usize` as cost counters do, and `scan n w`, what n steps of `1 + w` each cost, for bounds that grow with what keys cost to compare; `scan` is opaque, so a goal moves through it by `scan_step` and `scan_mono` ([ADR 0062](adr/0062-cost-bounds-in-contracts.md)); `total n c`, the saturating sum of `c j` for `j` below `n`, for a cost that changes from step to step, with `total_zero`, `total_step`, `total_mono` and `total_scan` ([ADR 0128](adr/0128-dependent-types-checked-by-z3.md)); `top xs n c`, the largest `c` of the first n elements, and `runs xs a m i c` and `steps xs a m i c`, the calls and iterations of the first i steps of a search over the m elements of xs from a, where c is each element's compare cost, with `runs_zero`, `runs_step`, `runs_top`, `steps_top` and `runs_same`, which the B+ tree's row searches are bounded by; `scan_call` and `scan_iter` step a loop whose iterations each cost a `scan`, and `sum_le` adds two bounds |
| [`Pia.Math.Log`](../lib/Pia/Math/Log.pia) | `bits`, `log2` and `clog2` over `usize`, the binary logarithms cost bounds are written with, and their laws as lemmas: halving takes a digit off, and `bits` is monotone; `bits` is opaque, so a goal uses the lemmas ([ADR 0062](adr/0062-cost-bounds-in-contracts.md)) |
| [`Pia.Coro.Stack`](../lib/Pia/Coro/Stack.pia) | `frames n f`, the bytes of n frames of f bytes, that a recursive function's `costs stack` bound is written with, and its lemmas `frames_zero`, `frames_one`, `frames_step`, `frames_mono`, `frames_call` and `frames_within`, which gives the bytes of frames promised with `@frame(n)`; opaque, so goals stay linear ([below](#pia-coro-stack), [ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)) |
| [`Pia.Coro.Switch`](../lib/Pia/Coro/Switch.pia) | The switch between stacks under coroutines: `prepare c stack f x` makes the context of a new stack that runs `f x`, `switch from to` suspends the running code in `from` and goes on with `to`, and `start from to stack f x` does both, for an `f` that captures from the frame that calls it, and `enter c` and `leave` around a resume say where the thread's own stack was left, for the C calls made meanwhile; a trusted `@lower` to assembly on x86_64 and arm64, tested by filling every register a call must keep ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md), section 5). It proves nothing of which stack is live, which the coroutines built on it do |
| [`Pia.Coro`](../lib/Pia/Coro.pia) | Coroutines on stacks of their own: `make` starts one, `resume` runs it to its next `yield` or its end, and `cancel` ends it and gives its stack back. A body suspends at any depth, through its `yielder`, on a stack as large as its code needs; `make_committed` takes the stack's memory when it is made, `on_big_stack` runs a call with no bound, and `make_deep` sizes the stack by the arguments, for a recursion. `lend` and `next` pass a slice of the coroutine's own buffer ([below](#pia-coro), [ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)) |
| [`Pia.Coro.Step`](../lib/Pia/Coro/Step.pia) | `step y d`, what running a generator gives: `Yielded` of a value on the way, or `Done` with what it ended with |
| [`Pia.Coro.Memory`](../lib/Pia/Coro/Memory.pia) | The memory under a stack: `commit at n` has the system back a range with memory now and says whether it could, and `guarded n` maps a stack with a page below it that no code may touch. `Pia.Coro` calls both. `take_signals at` has the calling thread handle its signals on such a stack, which `Pia.Task.Crew` and `Pia.Task.Fibre` do |
| [`Pia.Math`](../lib/Pia/Math.pia) | `sqrt` on `f32` and `f64`, proved correctly rounded over its bits and compiled to the hardware instruction by `@lower` ([ADR 0078](adr/0078-pia-lib-ops-with-proved-substitutions.md)) |
| [`Pia.Time`](../lib/Pia/Time.pia) | C++'s `<chrono>` durations, as types a metaprogram makes over a ratio |
| [`Pia.Test.Arb`](../lib/Pia/Test/Arb.pia) | Random values for tests: a source of recorded choices that a replay repeats, the concept `Arbitrary`, generators for integers, `bool`, floats, slices, options and UTF-8 text, combinators, and `@derive(arbitrary)` for records, distinct types, fixed arrays, variants and recursive types, each proved to return a value its type allows ([ADR 0101](adr/0101-property-based-tests.md), [meta](meta.md#random-values)) |
| [`Pia.Repl`](../lib/Pia/Repl.pia) | Sessions of proved definitions inside a Pia program, over the trusted C library of `//src/embed`: `start`, `fork` and `finish` a `@linear` `session`, `submit`, `redefine` and `forget` cells within its limits, `verdict_of`, `text`, `json`, `work` and `nodes` of a `receipt`, and the metaprograms `exports`, `submits` and `redefines`, where `R.exports "f" t` declares the session's function `f` as a reference of the arrow type `t`, lent from the session ([embedding](embedding.md#from-a-pia-program), [ADR 0139](adr/0139-embedded-repl-sessions.md)) |
| [`Pia.Test.Gen`](../lib/Pia/Test/Gen.pia) | Tests generated from a function's contract: boundary values, pairwise rows or covering arrays of strength 3 and 4, rows sampled from a seed, and a specification check and an oracle per case, run cases and examples, a theory's axioms over its terms, and properties over random values, `check`, of containers too, and walks over an API beside its theory's model, `walk` ([ADR 0056](adr/0056-tests-generated-from-contracts-and-theories.md), [meta](meta.md#tests-from-contracts)) |
| [`Pia.Theory.Assoc`](../lib/Pia/Theory/Assoc.pia) | What an associative container holds, the theory `Assoc` over its key type (with `Pia.Core.Order`'s `Eq`) and value type ([ADR 0129](adr/0129-a-catalogue-of-reusable-theories.md), [#1405](https://github.com/pia-language/pia-lang/issues/1405)): a `map k v` with `empty`, `has`, `get`, `key` (the stored key for one that is the same), `size`, `put` and `del`, each axiom one read after one write with no quantifier over the map; modelled in Lean by lists of entries whose keys are never the same, so nothing is trusted. Maps state their contracts as its `put` and `del` ([theories over types](theories.md#theories-over-types)) |
| [`Pia.Theory.Sorted`](../lib/Pia/Theory/Sorted.pia) | What an ordered associative container holds, the theory `Sorted` over its key type (with `Pia.Core.Order`'s `Ord`) and value type ([#1405](https://github.com/pia-language/pia-lang/issues/1405)): `Assoc`'s reads and writes with keys equivalent when neither is less, as in C++'s ordered containers, plus ranks, `below m x` (how many keys are less than x) and `nth m i` (the key of rank i), so a walk, a successor or a range is a run of ranks; modelled in Lean by sorted lists, so nothing is trusted |

### Numerics

| Module | What it gives |
|---|---|
| [`Pia.Float.Error`](../lib/Pia/Float/Error.pia) | Rounding error bounds for `f32` sums and dot products: exact sums as spec functions, γₙ, step lemmas for loops, and the kernels `sum` and `dot` proved finite and within their bound ([ADR 0038](adr/0038-float-kernels-against-real-theories.md), [verifier](verifier.md#floats-as-reals)) |
| [`Pia.Float.Exp`](../lib/Pia/Float/Exp.pia) | `exp` for `f32` on `x <= 0`, for softmax and SiLU, proved within 1e-7 relative of the real exp (Mathlib's `Real.exp`, through a theory modelled in Lean), and finite, in `[0, 1]` and at least 0.25 near 0; its interface exports the theory `RealExp`, modelled, and states the error against `RealExp.rexp`, so callers prove from it; within 5.95e-8 of libm's, measured ([ADR 0067](adr/0067-release-0-1-0-a-proved-small-llm.md), [verifier](verifier.md#floats-as-reals)) |
| [`Pia.Float.Trig`](../lib/Pia/Float/Trig.pia) | `sin` and `cos` for `f32` on `|x| <= 65536`, for RoPE, proved within 1e-7 of the real functions (Mathlib's `Real.sin` and `Real.cos`, through `RealTrig` modelled in Lean) and finite in `[-1, 1]`; its interface exports `RealTrig`, modelled, with bounds and the Pythagorean identity ([ADR 0067](adr/0067-release-0-1-0-a-proved-small-llm.md), [verifier](verifier.md#proved-sin-and-cos)) |
| [`Pia.Float.Nn`](../lib/Pia/Float/Nn.pia) | A transformer's activations: `softmax` with every output in `[0, 1]` and their sum within 5γₙ of 1, `sigmoid` in `[0, 1]`, `silu` no larger than its input, and `rmsnorm`'s outputs finite and bounded ([ADR 0067](adr/0067-release-0-1-0-a-proved-small-llm.md), [verifier](verifier.md#floats-as-reals)) |
| [`Pia.Scalar`](../lib/Pia/Scalar.pia) | The scalar theory tiles and layers are written over ([ADR 0091](adr/0091-models-as-pipelines-of-layers-over-tile-theories.md), step 1): `Fold`, a fold of steps `fold c a b lo hi` that a dot product, a matmul cell and a reduction share, stated by the axioms `fold_nil` and `fold_step`. Models for `i32` with wrapping (`wrap32`), `i8` products into `i32` (`widen8`) and `f32` (`float32`, the accumulator as its bits, so equal is the same float). `fold_split`, the k-split of a tiled matmul, is proved once over the theory, so it holds in every model; `step_error` bounds one `f32` step by its two roundings |
| [`Pia.Wrap`](../lib/Pia/Wrap.pia) | The ring laws of `i32` wrapping arithmetic ([ADR 0091](adr/0091-models-as-pipelines-of-layers-over-tile-theories.md), step 1): `wadd`, `wmul` and `wneg` with `add_assoc`, `add_comm`, `add_zero`, `add_neg`, `mul_assoc`, `mul_comm`, `mul_one` and `distrib`, each proved in Lean against Mathlib ([ADR 0061](adr/0061-lean-proved-facts.md)), since Z3 cannot prove distributivity of wrapping arithmetic. Call a law where a proof reorders a sum, such as a tree reduction or split-k partial sums |
| [`Pia.Linalg`](../lib/Pia/Linalg.pia) | Shape-generic linear algebra, proved once for every shape ([ADR 0090](adr/0090-shape-generic-linalg-through-theories-and-metaprograms.md), step 2): `matmul` of an `m x k` and a `k x n` row-major matrix of `i8` with `i32` sums, `plus` and `fill`, with the extents as arguments. Cell `(i, j)` of a product is `cell a b 0i32 i j k m k n`. The index `at2`, the element count `size` and `fits` are opaque, so a caller's goals never multiply symbolic extents; `size_of` turns the caller's own product into them |
| [`Pia.Linalg.Float`](../lib/Pia/Linalg/Float.pia) | The `f32` ops a transformer layer is built from, over flat row-major buffers (issue #672): `matvec`, `rmsnorm`, `softmax`, `accumulate` (a residual add), `swiglu`, `rope`, `store_column` (a KV cache write) and grouped-query `attention`. Each contract is stated over the opaque `bounded xs b`, every element finite and within `b` of 0, and proved from the kernels of `Pia.Float`; `weaken` and `slice` carry a bound to a larger `b` and to a slice. [`Pia.Llm.Llama`](llm.md)'s forward pass is written with them |
| [`Pia.Float.Matvec`](../lib/Pia/Float/Matvec.pia) | A matrix-vector product over a row-major `f32` matrix, each output proved finite and within `dot`'s bound of its row's exact dot product, as the opaque `row_ok` ([ADR 0067](adr/0067-release-0-1-0-a-proved-small-llm.md), [verifier](verifier.md#floats-as-reals)) |
| [`Pia.Float.MatvecGpu`](../lib/Pia/Float/MatvecGpu.pia) | `Pia.Float.Matvec`'s product on the GPU, one thread per output row, as a `result unit gpu_error` ([ADR 0068](adr/0068-gpu-compute-through-spirv-and-metal.md), step 6). On `Ok` each output is proved finite and within `gamma n` of its row's magnitudes plus `1.01² n flush (bw + bx + 6)` of the exact dot product, the opaque `row_ok`: the bound is proved from the GPU's float model, which may read a subnormal as zero ([verifier](verifier.md#floats-as-reals)). On a target with no Metal it evaluates to `Err Gpu_unavailable`. Each thread sums its row in order through `madd`, one step as a function of three floats, so the row's 84 goals take 20 seconds. `matvec2` and `matvec3` fuse two or three products of one shape against the same vector into one dispatch, thread `r` computing row `r` of each, with `matvec`'s bound on every output. An importer gets the `gpu_error` type with the interface. `Pia.Float.Error` has the step lemmas, `dot_step_device` and `dot_mag_device`, and `flush`, the smallest normal `f32`. |
| [`Pia.Float.Attention`](../lib/Pia/Float/Attention.pia) | Rotary position embeddings (`rope_freq`, `rope_vec`, `rope`, and `rope_t`, which computes each angle's cosine and sine once for every head), KV cache storage (`kv_store`, time-major, and `kv_store_t`, coordinate-major, which Pia.Llm uses for both caches so that scores and weighted sums run over contiguous memory), and grouped-query attention (`gqa_attention`) over a KV cache, proved finite and bounded independent of sequence length ([ADR 0067](adr/0067-release-0-1-0-a-proved-small-llm.md), [verifier](verifier.md#floats-as-reals)) |

### Stack depth of a recursion { #pia-coro-stack }

`Pia.Coro.Stack.frames n f` is what n frames of f bytes take. A recursive function states its stack bound with it, over the measure that its `decreases` names, and `frames_call m n f` is the step at the recursive call: the caller's frame and the callee's m frames fit in n when m is less ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)). A caller that knows how large the measure can be turns the bound into a constant number of frames with `frames_mono`:

```console
$ piac --emit=interface -o . lib/Pia/Coro/Stack.pia
```

<!-- example: depth.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Coro.Stack.Frames { frames, frames_call, frames_mono }

let rec total (n : u32) : u64
  costs stack <= frames (n + 1) (frame total)
  decreases n
= frames_call n (n + 1) (frame total);
  if n = 0 then 0 else n +| total (n - 1)

let total_byte (n : u8) : u64
  costs stack <= frame total_byte + frames 256 (frame total)
= frames_mono (n + 1) 256 (frame total);
  total n
```

### Coroutines on stacks of their own { #pia-coro }

A coroutine is code that can stop in the middle, hand a value to whoever runs it, and go on later from where it stopped. `Pia.Coro.make g` puts the function object `g` on a new stack without running it. `resume c x` runs it until it calls `yield`, which gives `Yielded v`, or until it returns, which gives `Done d` ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)).

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Alloc.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Blocks.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Pool.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Slab.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Gen/arm64_macos.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Pages.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Spans.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Tiers.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Heap.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Cache.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Coro/Memory.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Coro/Switch.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Coro/Step.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Coro/Stack.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Coro.pia
```

<!-- example: evens.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Mem.Alloc.Allocators
import Pia.Coro.Coroutines { yielder, make, resume, yield, cancel }
import Pia.Coro.Step.Steps { step }

(* The even numbers below n, one at a time, and how many there were. *)
let sum_evens (n : u32) : u64
= let evens = let [n] (k : borrowed inout mutable yielder u32 u8) (x : moved u8) : u32 =>
    (let count : mutable u32 = 0 in
     let i : mutable u32 = 0 in
     let over : mutable bool = false in
     while i < n && over = false decreases n - i do
       (if i % 2 = 0 then
         (match yield k i with
          | Ok _ -> count <- count +| 1
          | Err _ -> over <- true));
       i <- i + 1
     done;
     count) in
  match make evens with
  | Err _ -> 0
  | Ok c ->
    let g : mutable = c in
    let sum : mutable u64 = 0 in
    let left : mutable u32 = n in
    while g.live && left > 0 decreases left do
      (match resume g 0 with
       | Yielded v -> sum <- sum +| v
       | Done _ -> ());
      left <- left - 1
    done;
    cancel g;
    sum
```

`x` is what the body's `yield` returns, as `Ok x`, and what the first `resume` passes to the body itself. A coroutine that is only read from is sent a number that it ignores, since a parameter cannot be `unit`.

What the types and proofs hold you to:

- **`resume` needs `g.live`.** A coroutine that has ended is not resumed: that is a goal at each call, and `Done` says `g.live = false`.
- **A coroutine is ended.** `coro` is `@linear`, so forgetting `cancel` is an error. Cancelling one that is suspended runs it once more, and its `yield` returns `Err Cancelled`, so what its frames own is dropped.
- **What the body borrows stays lent** for as long as the coroutine is used, and what crosses with `yield` and `resume` is `moved`.
- **The stack is large enough.** `make` reads the depth of the body's code from the object. A body with no such number, such as one that recurses, does not compile.

A body can yield from any depth, by passing its `yielder` on. One that recurses has a depth that depends on its arguments, so it is a record with two functions: `room g`, the bytes that `apply g` needs, and `apply` itself, whose `costs stack <= room g` is proved. `make_deep` calls `room` to size the stack. `tests/std/Inputs/coro_run.pia` walks a tree this way, with `Pia.Coro.Stack.frames` as the bound and `@frame(512)` to turn frames into bytes.

`lend k b` yields a slice of the body's own buffer, copying nothing, and `next g x` reads it. The slice is lent from the coroutine, so using it after the next `next` or `cancel` is an error (`tests/std/coro_errors.pia`).

[Coroutine patterns](coroutine-patterns.md) has the shapes to start from: a walk of a tree, a parser that asks for input, a pipeline, a generator that lends its rows, a stackless generator inside a coroutine, and green threads that share a job or play in rounds.

A coroutine runs on the thread that resumes it, and one at a time. A call of a C function in a body runs on the thread's own stack, so C gets the room it would have in a C program, and may call back into Pia and run coroutines there. So does a call into another module whose interface states no stack bound, such as the heap's, which is how a body makes a vector, a box or a coroutine of its own. `@stack(n)` on an `extern` keeps the call on the coroutine's stack, which saves two switches.

**A call that nothing bounds** runs on a stack of its own. `on_big_stack n f x` maps n bytes with a page below them that no code may touch, runs `f x` there and gives the stack back. Running past the end stops the program, as on a thread's stack, and never writes to other memory. The caller's own bound counts only the way there and back, so a coroutine can call a recursive parser it has no bound for. `--trust-report` lists each use.

**A body that owns a `@linear` value**, such as another coroutine, takes it as a parameter: `make_owning c undo body` runs `body c k x`. A coroutine can be cancelled before its body begins, and then `undo c` consumes what the body never had. A body that captures such a value itself is refused by `make`.

**Memory as a stack grows.** A stack is address space until its pages are touched, so a system that is out of memory when a stack grows ends the program, as it does for any thread. `make_committed` and `make_deep_committed` have the system back the whole stack when it is made, so the lack is `Err OutOfMemory` there. On Linux that uses `MADV_POPULATE_WRITE`, or locking the pages where the kernel is older than 5.14, and on macOS locking them. A system set to overcommit may still end another process to find the memory.

### Algorithms

C++'s `<algorithm>` and `<numeric>` on slices. Each takes its comparison or operation as a function value and is proved once, for every element type and every such function ([ADR 0043](adr/0043-generic-definitions-proved-once.md)).

| Module | What it gives |
| --- | --- |
| [`Pia.Core.Algo.Search`](../lib/Pia/Core/Algo/Search.pia) | `find`, `count`, `contains`, `equal`, `mismatch`, `search`, `min_element`, `is_sorted` and the rest of the non-modifying algorithms |
| [`Pia.Core.Algo.BinarySearch`](../lib/Pia/Core/Algo/BinarySearch.pia) | `lower_bound`, `upper_bound`, `equal_range` and `binary_search` |
| [`Pia.Core.Algo.Modify`](../lib/Pia/Core/Algo/Modify.pia) | `fill`, `copy`, `copy_backward`, `swap_ranges`, `reverse`, `replace`, `shift_left` and `shift_right` |
| [`Pia.Core.Algo.Remove`](../lib/Pia/Core/Algo/Remove.pia) | `remove`, whose contract says where each kept element goes |
| [`Pia.Core.Algo.Numeric`](../lib/Pia/Core/Algo/Numeric.pia) | `iota`, `accumulate`, `reduce`, `inner_product`, the scans and `adjacent_difference` |
| [`Pia.Core.Algo.Permutation`](../lib/Pia/Core/Algo/Permutation.pia) | The multiset spec functions that sorting states its results with |
| [`Pia.Core.Algo.Sort`](../lib/Pia/Core/Algo/Sort.pia) | `insertion_sort`: sorted, and a permutation of its input |
| [`Pia.Core.Algo.Heap`](../lib/Pia/Core/Algo/Heap.pia) | The heap operations, and `sort` as a heap sort |
| [`Pia.Core.Algo.PartialSort`](../lib/Pia/Core/Algo/PartialSort.pia) | `partial_sort` and `nth_element` |
| [`Pia.Core.Algo.Partition`](../lib/Pia/Core/Algo/Partition.pia) | `is_partitioned`, `partition_point` and `partition` |
| [`Pia.Core.Algo.Merge`](../lib/Pia/Core/Algo/Merge.pia) | `merge` of two sorted ranges |
| [`Pia.Core.Algo.Set`](../lib/Pia/Core/Algo/Set.pia) | `includes`, `set_intersection` and `set_difference` on sorted ranges |
| [`Pia.Core.Algo.SetUnion`](../lib/Pia/Core/Algo/SetUnion.pia) | `set_union` |
| [`Pia.Core.Algo.SetSymmetric`](../lib/Pia/Core/Algo/SetSymmetric.pia) | `set_symmetric_difference` |

## Memory

Allocators, boxes, vectors, maps and sets, with no garbage collector and every allocation fallible ([ADR 0026](adr/0026-memory-manager.md), [ADR 0041](adr/0041-allocator-semantics-as-a-theory.md), [ADR 0042](adr/0042-lifetimes-liveness-and-escape-analysis.md)).

| Module | What it gives |
| --- | --- |
| [`Pia.Mem.Alloc`](../lib/Pia/Mem/Alloc.pia) | `oom`, the one way an allocation fails; the concept `Allocator a t r`, an allocator of `t`s lent from the region `r`; the bump allocator `bump t r`; and `heap`, the process's heap over malloc and free, which a box over a concept leases an object too large for its line from (`make Heap v`) |
| [`Pia.Mem.Box`](../lib/Pia/Mem/Box.pia) | `box t`, an owning box of one `t` in a slot of its type's object cache ([`Pia.Mem.Cache`](../lib/Pia/Mem/Cache.pia), [ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md), section 6), so it names no region and no allocator: `make v` boxes v, or returns `OutOfMemory`, and `unbox`, `free` and a box's drop give its slot back. Its fullness is spec-only state, so a use after `release` is a failed goal; its type parameter is `@unsized`, so it may be a concept, and `box Shape` holds any type that meets `Shape` ([tour](tour.md#boxes-over-concepts), [ADR 0046](adr/0046-box-over-a-type-or-a-concept.md)) |
| [`Pia.Mem.Cache`](../lib/Pia/Mem/Cache.pia) | One object cache per type on each thread, for boxes ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md), section 6; [ADR 0132](adr/0132-types-share-spans-through-one-span-pool.md), section 7): the static `objects.cache t`, a heap ([`Pia.Mem.Heap`](../lib/Pia/Mem/Heap.pia)'s `local`) that lends only slots of one `t`, on runs of the pool every type shares ([`Pia.Mem.Spans`](../lib/Pia/Mem/Spans.pia)), made by its thread's first `take` from a sealed permit and kept apart from the default heaps by its own owner `home`. `take` lends one slot, `give` takes it back, on whichever thread it is called, and `trim<t>` gives the pool's idle pages back to the system at once; without it, a cache keeps one idle run, and the pool a few idle spans for whichever type needs them next ([#1258](https://github.com/pia-language/pia-lang/issues/1258), [#2026](https://github.com/pia-language/pia-lang/issues/2026)). `@trusted` for one fact, that a lease of its owner was taken from its type's cache on the thread its number names, proved in `tests/lean/Threads.lean` |
| [`Pia.Mem.Blocks`](../lib/Pia/Mem/Blocks.pia) | The protocol of every freeing allocator ([ADR 0100](adr/0100-freeing-allocators.md)), as the theory `Blocks`: a `heap` of live blocks, `none`, `live`, `take` and `give`, with a block going free to live to free; modelled in Lean by sets of block numbers, so the heap has no bound. A second theory, `Listed`, is of a list of given-back blocks linked through their own first words, each on it once: `push`, `first`, `rest` and `has`, modelled in Lean by lists with no block twice; a type's default heap keeps one, and proves that a block on it, or in the word of blocks it keeps, is live and lent to nobody. Each allocator keeps a spec-only `heap` and says what `take` and `give` do as the theory's `take` and `give` |
| [`Pia.Mem.Capacity`](../lib/Pia/Mem/Capacity.pia) | How big a buffer to take for n bytes ([ADR 0114](adr/0114-owned-strings-and-maps-that-give-back-what-they-hold.md), section 1), by the target's cache line, page and caches (`Target.cache_line`, `Target.page_size`, `Target.l1d_bytes`, `Target.l2_bytes`, [ADR 0049](adr/0049-targets-are-theories.md)): `capacity_for n` rounds n up to a whole line up to a quarter of L1 data, to a whole page then a line up to L2, and to a whole eighth of L2 then a line past it. It is proved at least n, at least a line, a whole number of lines (`multiple`, `multiple_is`), and to grow with n (`capacity_grows`), on every target; `sized` and `sized_grows` say the same for any line, page and caches, and `round_up` is the rounding under them |
| [`Pia.Mem.Pool`](../lib/Pia/Mem/Pool.pia) | A freeing allocator ([ADR 0100](adr/0100-freeing-allocators.md)): `pool t r`, blocks of `size` elements over a caller's buffer, with its free list as side metadata, 8 bytes a block; `reset`, `take`, which hands out a block that was not live or `OutOfMemory` with nothing changed, and `give`, which takes it back; and `lease t r`, the `@linear` block every freeing allocator hands out, whose slice cannot be used once it is given back; and the `Freeing a t r` concept (`ready`, `blocks`, `owner`, `take`, `give`), so code generic over any allocator that frees is proved against the laws of `Pia.Mem.Blocks`. A lease is `@sealed`: only Pool, Slab, Heap and SparseHash make one. `Lease a t r` is `Freeing` where holding a lease proves its block live, `hold m b` ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md), section 6), so many boxes can share one allocator; `Pia.Mem.Heap.typed` meets it. A pool's id is at least 0 |
| [`Pia.Mem.Release`](../lib/Pia/Mem/Release.pia) | The `Release t r` concept ([ADR 0114](adr/0114-owned-strings-and-maps-that-give-back-what-they-hold.md), section 2, as amended): what a container needs of an element to give back what it holds. `release x` ends x, at a cost a container names as `cost of release x`, and hands back the byte lease it held as an `option`, for the container to give to its own allocator, and the spec functions `holding x`, `holder x` and `held_at x` say whether it holds one, from which allocator and which block, so the container's `give` is proved. Every integer, float and `bool` is an instance that releases nothing, so a container of them pays nothing; a type that holds a lease names it. An element holds at most one lease. The `Clone t r` concept makes a copy of an element that holds memory: `needs x` says how many bytes a copy needs (0 for one that holds nothing), and `clone x l` returns a value the same as x (`same`, from `Eq`) that holds the lease `l` the container took from its own allocator, or nothing when `l` is `None`; every integer and `bool` clones as itself, and [`Pia.Text.String`](../lib/Pia/Text/String.pia)'s strings clone into a block of `capacity_for (size x)` bytes when they do not fit inline. A hash map's `copy` clones its keys with it |
| [`Pia.Mem.Slab`](../lib/Pia/Mem/Slab.pia) | A freeing allocator of blocks of 1 to 64 slots by size class ([ADR 0100](adr/0100-freeing-allocators.md)), for sparse hash groups: `slab t r` over `n` spans of 64 slots, each given a class when one needs room, and retired to serve any class once all its blocks are free again, so arrays that double up the classes reuse the spans they leave; `reset`, `take p k`, a lease of at least `k` slots rounded up to a power of two, and `give`, both O(1); `reserve p k` readies a span of `k`'s class without taking a block, and when it returns true, `ready p k` proves the next `take p k` succeeds; `apart` proves two live blocks' slots disjoint |
| [`Pia.Mem.Vec`](../lib/Pia/Mem/Vec.pia) | `vec t a r`, a growable vector, C++'s `std::vector` with every growth fallible. It takes a `Pia.Mem.Pool.Freeing` allocator by move at `with_capacity`, such as the default heap's `Pia.Mem.Heap.of_heap<t> h`, holds its buffer as a lease (`v.buf.slot`), gives the old buffer back when it grows, and is ended by `free` (which closes the allocator) or `reclaim` (which returns it); `empty<t>` makes one on `t`'s default heap, `Pia.Mem.Heap.global t`; its elements meet `Pia.Mem.Release.Release`. Each operation has proved cost bounds ([tour](tour.md#cost-bounds)), the allocator's included through the concept's: `push` is amortised constant, at most 2 iterations plus what it takes out of the potential `phi v.len (len v.buf.slot)`, and at most 34 calls; `free` costs what closing the allocator does, `closing v.alloc`; `get`, `set` and `pop` make no calls and run no loop |
| [`Pia.Mem.OwnedVec`](../lib/Pia/Mem/OwnedVec.pia) | `vec t a ga r`, a growable vector whose elements may own memory, such as strings ([ADR 0133](adr/0133-ropes-of-page-sized-leaves.md), step 1). Beside its buffer's allocator `a` it takes a byte allocator `ga` by move at `with_capacity` (`empty<t>` uses the default heaps), and keeps each element's block a live block of it that no other element holds. `push v x` moves `x` in when it holds nothing or a block `take_bytes v n` lent (`takes v x`), growing to twice plus one and moving the elements over; on failure `x`'s block goes back. `pop v` moves the last element out, still `takes v`, so popping, changing and pushing it back cannot fail. `give_bytes` takes back an unused block, and `free` gives every element's block back through `Pia.Mem.Release.Release`, then the buffer, and ends both allocators |
| [`Pia.Mem.HashKeyed`](../lib/Pia/Mem/HashKeyed.pia) | Inserting into a `Pia.Mem.HashMap` `flat_hash_map` by a borrowed form of its keys ([ADR 0114](adr/0114-owned-strings-and-maps-that-give-back-what-they-hold.md), section 3): `let e, inserted = insert_by m w y ?` adds a key made from `w` with value `y`, unless a key matching `w` is there, and gives its slot and whether it added one, as `insert` does; `e <- v` then writes the value in that slot with no second search (`put_at_by m w e v`), and `e` reads through it (`read_by m w e.at`), so a word count is `let e, inserted = insert_by m w 1 ? in if inserted then () else e <- e +\| 1`. The key is made in the map's byte allocator through `Make`, only on a miss, so count-words copies each word in once. Its contract is over `found_by` (some key matches `w`) and `at_by`, besides `stored`, and it is proved for every `Keyed` key type. A module of its own, so the maps' other importers need not import `Pia.Mem.Keyed` |
| [`Pia.Mem.Map`](../lib/Pia/Mem/Map.pia) | Maps and sets ([ADR 0092](adr/0092-maps-and-sets.md)): the concepts `Map c k v` and `Set c k`, stated over a model, `holds m x`; `Assignable c v`, a place a value can be moved into with `assign d x`, which an option cell meets ([ADR 0103](adr/0103-loans-end-at-writes-unless-kept.md)); `flat_map k v ka va r` and `flat_set k ka r`, C++'s `std::flat_map` and `std::flat_set`, sorted keys searched by binary search, each buffer a lease from its own `Pia.Mem.Pool.Freeing` allocator, by default a [`Pia.Mem.Heap`](../lib/Pia/Mem/Heap.pia) `typed`, taken once, by move, by `with_capacity`; a growth gives the old buffers back, `free` gives them back and closes the allocators, and `reclaim` gives them back and returns the allocators, ready, as a tuple. Its keys and values meet `Pia.Mem.Release.Release` and hold nothing (`holding x = false`, true of every number), so an erase gives nothing back. An erase keeps its room for the next insert, as C++'s containers do, and `compact m ?` (or `compact s ?`) moves the entries into blocks just big enough for them and gives the old ones back ([#1075](https://github.com/pia-language/pia-lang/issues/1075)). `with_capacity`, `size`, `contains`, `get`, `insert`, `erase`, `compact`, `free`, `reclaim`, and `from_entries`, `from_keys` and `from_sorted` to build one from a slice. Every key stays across an insert and every other key across an erase, a failed allocation leaves the container as it was, and the kernels under them are proved once for every ordered key type. The B-tree `map` follows; and `ref v r`, the proxy a container lends for one of its values with `let r = m.[k]` ([ADR 0103](adr/0103-loans-end-at-writes-unless-kept.md), section 4), a one-cell view of the value and its slot `at`, which reads through wherever a `v` is wanted, is written by `r <- v` through the container's `set`, and whose loan `drop r` ends where the reader can see it; and `spot`, where `entry m k ?` found `k` or made room for it, with `found` saying which; a map's `insert m k v ?` returns one too, with whether it added `k`, as the tuple `(e, inserted)`. The concepts `OrderedAssociative c k v` and `HashedAssociative c k v` state a map through a theory instead ([#1405](https://github.com/pia-language/pia-lang/issues/1405)): `view m` is a [`Pia.Theory.Sorted`](../lib/Pia/Theory/Sorted.pia) or [`Pia.Theory.Assoc`](../lib/Pia/Theory/Assoc.pia) map, every call requires and keeps `intact m && agree m` (`intact` is what the container needs besides `agree`: `valid` for most, `valid`, `lent` and `owns` for the sparse tables), and `size`, `contains`, `get`, `insert` and `erase` each say what they read from it or do to it, so a client proves from the theory's laws alone. `OrderedSet c k` and `HashedSet c k` do the same for sets, over a theory map to `bool`. `flat_map` and `flat_set` meet the ordered ones: the spec field `abs` is the view, `with_capacity`, `from_entries`, `from_keys` and `from_sorted` give `agree`, and `agree_at` (and the map's `agree_ix`) say what it means at a key (and at an entry) |
| [`Pia.Mem.Flat`](../lib/Pia/Mem/Flat.pia) | The flat map and set on their element types' default heaps ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md), step 10): `empty<k, v>` makes a `Pia.Mem.Map.flat_map` over handles to the default heaps of `k` and `v` (`Pia.Mem.Heap.global`), and `empty<k>` a `flat_set` over one of `k`'s, both with no allocator to name. Use and free them with `Pia.Mem.Map`'s functions. It is a module of its own so that Map, and the trees built on it, need not import the heap |
| [`Pia.Mem.HashMap`](../lib/Pia/Mem/HashMap.pia) | Unordered maps and sets over `Hash` ([ADR 0092](adr/0092-maps-and-sets.md), step 4): `flat_hash_map k v ka va ga r` and `flat_hash_set k ka ga r`, C++'s `std::unordered_map` and `std::unordered_set` laid out as Abseil's flat tables, with keys (and values) inline in a linearly probed table that wraps at its last slot and a byte of each key's hash per slot. Each buffer is a lease from a `Freeing` allocator of its element type, taken once, by move, when the map is made, by default a [`Pia.Mem.Heap`](../lib/Pia/Mem/Heap.pia) `typed`; growth takes new leases and gives the old ones back; an `erase` keeps its slot for the next insert, as C++'s containers do, and `compact m ?` shrinks the table to the fewest buckets its entries need and gives the old one back ([#1075](https://github.com/pia-language/pia-lang/issues/1075)); and `free` gives every lease back and ends the allocators, while `reclaim` gives every lease back and returns the allocators, ready, for the next map's `with_capacity`, so a program that makes and frees many maps makes its heaps once. Its invariant `valid` says, through the opaque `held`, that the allocators are ready and the leases live in them. Keys and values that hold memory, as their [`Release`](../lib/Pia/Mem/Release.pia) instance says ([ADR 0114](adr/0114-owned-strings-and-maps-that-give-back-what-they-hold.md)), hold it from the tag allocator `ga`, and `valid` also says each live entry's blocks are `ga`'s and no two entries share one, so `erase`, an overwrite, `retain` and `free` give them back; keys are moved into and out of their slots, never copied, so a `@linear` key such as a `Pia.Text.String` string can be one, though a key or value passed to `insert` must still hold nothing for now (`holding x = false`: an inline string, or any number); `extend`, `from_entries` and `from_keys` take entries that hold nothing, and `copy` clones each key through `Pia.Mem.Release.Clone` into blocks of the new map's tag allocator, taking values that hold nothing. A write through `find`'s view is unchecked by the map, so after one, `values_written` proves that values which hold nothing (every number) keep it valid. `with_capacity`, `size`, `contains`, `get`, `insert`, `erase`, `from_entries`, `from_keys` and `free`; `empty<k, v>` (and `empty<k>` for a set) makes one on its element types' default heaps, `Pia.Mem.Heap.global`. Entries are reached three ways ([ADR 0103](adr/0103-loans-end-at-writes-unless-kept.md), section 4): moved out by `take` (the key must be there), `consume`, or `move m k d` into anything that meets `Assignable`, such as an option cell, leased by `find` (a one-slot view of a map's value), or written in place by `update m k { val = v }`; and indexed with the key proved present: `m.[k]` reads the value (`value`), `m.[k] <- v` writes it, and `let r = m.[k]` lends a `ref` through `index` that reads through to the value (`read`) and that `r <- v` writes at the slot `index` found (`set`), each with a contract over the map's model, while `s.[x]` reads a set's element and never writes it; and upserted in one search by `let e = entry m k ?`, which finds `k`'s slot or makes room for it and returns a `spot`, after which `e <- v` writes or inserts with no second search and no failure (`put_at`), and `let e, inserted = insert m k v ?` gives `k`'s `spot` and whether it added `k` (a tuple, [ADR 0112](adr/0112-core-tuples-and-multiple-results.md)), so `e <- w` after it overwrites with no second search; and walked by `for e in m`, which visits every entry through `begin`, `more`, `item`, `advance` and `left` over a cursor, the slot it is at. `retain m f` keeps exactly the entries whose keys `f` accepts, sweeping until a sweep erases nothing, and `extend m src ?` grows `m` once to hold both and inserts what it lacks, so on success `m` holds the union; both work on sets too. The set operators are walked and built with no view value ([ADR 0105](adr/0105-ranges-walks-and-set-operators.md), section 4): `for x in a & b` visits the elements both sets have, `a - b` those of `a` that `b` lacks, `a | b` each element of either once, and `a ^ b` those of exactly one, allocating nothing, and `extend s (a | b) ?` inserts every element of the operation into `s` with one fallible call. Each element is proved to be one of the operation's. Maps take the operators by key, and values fold from left to right: an entry of `a & b`, or of `a | b` whose key both have, has `b`'s value, and `extend m (a | b) ?` gives a key `m` lacks the value the walk would. A key hashes to its slot, so it is never written in place: `update m k { key = k2; val = v }` (or `update s k k2` for a set) inserts the new key and takes the old one, and leaves every key as it was when the allocation fails; whole containers swap in O(1) with `swap a b`, which ends every loan from either, and `copy b km vm gm ?` makes a new one from other allocators with the same keys and values, so a copy is never implicit; while a lease is live, `insert`, `erase` and the rest that move entries are rejected at build time. A search is proved to find a key exactly when the table holds one, an erase shifts keys back so no tombstone is left, and the table grows at three quarters' load, once, to twice its buckets: a search wraps from the last slot to the first, so every search meets an empty slot and an insert never grows twice. The kernels are proved once for every `Hash` key type. Both refine `Pia.Theory.Assoc` ([ADR 0129](adr/0129-a-catalogue-of-reusable-theories.md)): every writer says what it does to `view m`, an associative map (to `true` for the set), under the invariant `agree m`, so they meet `HashedAssociative` and `HashedSet` ([map_theory](../tests/std/map_theory.pia)). The node tables are [`Pia.Mem.NodeHash`](../lib/Pia/Mem/NodeHash.pia); the sparse ones are [`Pia.Mem.SparseHash`](../lib/Pia/Mem/SparseHash.pia) |
| [`Pia.Mem.NodeHash`](../lib/Pia/Mem/NodeHash.pia) | The node unordered maps and sets ([ADR 0092](adr/0092-maps-and-sets.md), step 4): `hash_map k v ka va ia ga r` and `hash_set k ka ia ga r`, C++'s `std::unordered_map` and `std::unordered_set`, whose entries never move while they are in the map. The table is a linear-probing table of keys, entry ids and tags, run by `Pia.Mem.HashMap`'s kernels with the ids as its values; each entry is a key and a value at its id in a [`Pia.Mem.Nodes`](../lib/Pia/Mem/Nodes.pia) store, on segments of 64 entries, and an erase that empties a segment gives its blocks back to the allocators at once ([#1075](https://github.com/pia-language/pia-lang/issues/1075)), while the table keeps its buckets, as a flat table does. A rehash moves keys and ids, never an entry. Four `Freeing` allocators (keys, values, `u32` ids and tag bytes), by default [`Pia.Mem.Heap`](../lib/Pia/Mem/Heap.pia) `typed`s, are taken once, by move, by `with_capacity`; the store and the table share them, growth gives the old table back and `free` gives every lease back and closes them. An element passed in must hold nothing (`holding x = false`, true of every number), as for the flat tables. The model is `stored` and `valued` (x's key is paired with an entry whose value is y). `with_capacity`, `size`, `contains`, `get`, `insert` (`let e, inserted = insert m k v ?`), `put`, `entry` and `put_at` (`let e = entry m k ?` then `e <- v`), `erase`, `take`, `consume`, `free`, `reclaim` (which frees and hands the allocators back, ready), and `for e in m` and `for x in s`. The kernels that link the table's ids to the store's entries are proved once for every `Hash` key type, and the records see them only through the opaque `shaped`, so every record function is proved once too, not at each instance. Every operation states its cost ([ADR 0062](adr/0062-cost-bounds-in-contracts.md#amendment-2026-12-10-key-weights)), as `Pia.Mem.HashMap`'s do: a search costs a hash and one step of `1 + cost of same` per entry; `insert` and `entry` cost a search, at most one rebuild when the table grows, through `heft`, what hashing every stored key costs, plus the node store's `prepare`; `erase`, `take` and `consume` cost a search, the backward shift and the store's `remove`. `find`, indexing, `update`, `retain`, `extend`, the set operators, `from_entries`, `from_keys` and `copy` follow; the node sparse tables are `Pia.Mem.NodeSparse` `empty<k, v>` (and `empty<k>` for a set) makes one on its element types' default heaps, `Pia.Mem.Heap.global`. Both refine `Pia.Theory.Assoc` as the dense tables do, so they meet `HashedAssociative` and `HashedSet`. |
| [`Pia.Mem.Spans`](../lib/Pia/Mem/Spans.pia) | The one pool of pages that every type's heap cuts its small blocks from ([ADR 0132](adr/0132-types-share-spans-through-one-span-pool.md), [#2026](https://github.com/pia-language/pia-lang/issues/2026)): 16 KiB units in spans of 1 MiB. `share h ?` gives a `runs`, a handle of no bytes whose spec-only books say which runs it holds, `take g c lim ?` lends a run of one or two units and `give` takes it back. A span with no run lent stays charged while few are idle, and past that each `give` returns one to the system, so the system is asked seldom. Past its first 8 MiB the pool is mapped with 2 MiB pages where the system has them (Linux), and gives them back whole |
| [`Pia.Mem.Tiers`](../lib/Pia/Mem/Tiers.pia) | One type's blocks of 8 B to 32 KiB, on runs of that pool: a [`Pia.Mem.Slab`](../lib/Pia/Mem/Slab.pia) whose spans lie wherever the pool had room. A tier reserves no address space for blocks, takes a run when a block of it is first lent and gives it back when none is, but for the last, and its books start inside one page and move to larger ones as it grows, so a type with a few boxes costs a page of books and a run. Two live blocks never overlap, in one tier or in two types', which is proved from what the pool promises alone |
| [`Pia.Mem.Heap`](../lib/Pia/Mem/Heap.pia) | The heap over mapped pages ([ADR 0100](adr/0100-freeing-allocators.md), amended), TCMalloc's size classes and free lists proved: four tiers of [`Pia.Mem.Slab`](../lib/Pia/Mem/Slab.pia) over bytes from [`Pia.Sys.Pages`](../lib/Pia/Sys/Pages.pia), with units of 8 B, 512 B, 32 KiB and 2 MiB, so `take h n` hands out a lease of at least n bytes and at most twice n up to 128 MiB, and `give` takes it back, both O(1). A block over 128 MiB is mapped on its own when it is taken and unmapped when it is given back, as TCMalloc and jemalloc map huge allocations, up to 64 live at once per heap, so a map grows until memory runs out, not its largest size class (#1030). A freed block of whole 16 KiB pages stays charged to the process while the heap keeps no more than 4 MiB of such blocks, so taking it again costs no system call, and past that it is released to the system (#1153). Smaller blocks give memory back by the page while the heap runs ([#1258](https://github.com/pia-language/pia-lang/issues/1258)): once no block of a 16 KiB page (up to 512 B) or of a 32 KiB span (up to 32 KiB) is live, it joins a queue that keeps the last 1 MiB of each kind charged, and the oldest past that is released, so dropping a million boxes leaves at most that much. `trim h` releases every idle page at once, on a heap, a `typed` or a `global t`; the heap's addresses stay reserved until `close`. `make s n0 n1 n2 n3` maps each tier and its books and gives the heap an owner no other allocator has, a negative number counted by the atomic module state `minted`, committed as they are touched; one `Pia.Mem.Blocks` heap says which blocks of all four tiers are live. `typed t r` lends elements of any scalar type `t` from it, `n * size_of t` bytes cast to `[t]`, made with `of_heap`, and is a `Freeing` and a `Lease` instance, whose `hold` is the one fact the file trusts, proved in `tests/lean/Tokens.lean`; `take_leases m n` lends a directory of n empty leases of `t` from the same bytes, and `give_leases` takes it back once every lease is gone from it, for segmented containers ([ADR 0116](adr/0116-red-black-tree-map-on-segmented-storage.md)). A heap, and a `typed` holding one, is `@linear`: it is never copied, so two copies can never hand out the same block, it is handed on only by moving it, and `close` ends it: it requires the heap well formed and unmaps every tier that lends no block, so making and freeing heaps runs in bounded address space, while a tier that still lends one gives its pages back and stays mapped. Each element type has a default heap ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md), section 7), the static `typed.default t`, which takes nothing until it is first taken from. Its blocks up to 32 KiB lie in two [`Pia.Mem.Tiers`](../lib/Pia/Mem/Tiers.pia) on runs of one pool that every type shares ([ADR 0132](adr/0132-types-share-spans-through-one-span-pool.md), [#2026](https://github.com/pia-language/pia-lang/issues/2026)), at most 4 GiB of blocks up to 512 B for one type; larger ones come from one heap for the process. The pool and that heap reserve the target's `Target.heap_bytes` of address space between them (512 GiB on both targets; `piac --heap-bytes` changes it), committed only as it is used, and ask for half as much where the system refuses it. `share<t>` gives a handle to it, `global t`, a `Freeing` instance with spec-only books of the blocks the handle holds, so a lease of the shared heap is proved live in the handle that took it (`tests/lean/Threads.lean`); code that names no allocator, such as a container's `empty`, takes from it and still frees. Each thread has a default heap of its own for each type ([ADR 0132](adr/0132-types-share-spans-through-one-span-pool.md), section 7), so a take touches nothing that threads share. A lease may move to another thread, and `give` there puts the block in the inbox of the thread that took it, with one atomic swap and no loop; that thread takes up to two blocks home at each of its takes. A thread's heap starts as a `permit`, `@linear @sealed`, which its first take spends, so it makes each once. Every default heap has the owner `home`, below every owner `make` mints, and a lease of `t` goes back only to a heap of `t`. No `unsafe` and no malloc |
| [`Pia.Mem.Nodes`](../lib/Pia/Mem/Nodes.pia) | The entry store under the node maps and sets ([ADR 0092](adr/0092-maps-and-sets.md), amendment of 2026-12-08): `nodes k v ka va ia r` keeps each entry's key and value by id on segments of `1 << bits` entries (64 by default), taken from `Freeing` allocators given once to `make`. `store g x y` puts an entry under a free id and returns it, `get_key`, `get_value` and `set_value` read and write it, and `remove g w` frees the id, giving the segment's key and value leases back to the allocators as soon as its last entry goes, so an emptied node table holds no entry memory. Ids stay put while the store grows. The model is `used`, `key` and `value`, opaque, and the books are behind the opaque `books`, so an importer's goals never see the segments or masks. Its operations state their costs ([ADR 0062](adr/0062-cost-bounds-in-contracts.md#amendment-2026-12-10-key-weights)), so an importer imports `Pia.Math.Cost.Scan` too: `remove` costs at most 35 calls and no loop step, and `prepare`, which readies the slot `place` fills, drops at most one full segment per open-stack entry and skips at most one stale hole per hole (`scan` steps), then grows the books at most once, seven steps a segment (`books_steps`) |
| [`Pia.Mem.Shared`](../lib/Pia/Mem/Shared.pia) | One allocator shared by many boxes ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md), section 6), such as a heap a request makes for its budget. `share` puts it in a cell, a one-element buffer, and hands out a `maker`, the one `@linear` handle that takes blocks, and a `giver`, which boxes copy to give theirs back. `make_in c g v` boxes v as a `box_in t a r`, or returns `OutOfMemory` once the budget is spent; `get_in`, `set_in` and `drop_in` use it. No handle threads the allocator's state: each give is proved by `hold` on the box's own lease (`Pia.Mem.Pool.Lease`). `unshare` hands the allocator back, ready and with no live block, only when it is `vacant`, a check at run time, and otherwise returns the maker; `end_cell` then ends a local cell, which would otherwise still own the allocator. A box over a concept is made in the shared allocator too: with Shared, Pool and Alloc imported, `S.box_in C a r` is a box over `C` whose object is in a block of the allocator's words (`block_in`), and `make_in c g v` makes one and `drop_in` drops the object and gives the block back (`free_block`); each of `C`'s requirements is called on it as on a `box C`, and `x.b` lends the box itself. `@trusted` for the one fact it assumes when it reads the cell: the allocator is ready with the handle's owner, which every function here keeps |
| [`Pia.Mem.Segments`](../lib/Pia/Mem/Segments.pia) | A growable array over equal segments that never move ([ADR 0116](adr/0116-red-black-tree-map-on-segmented-storage.md)), the storage under the red-black tree map: `segs t r` holds a [`Pia.Mem.Heap`](../lib/Pia/Mem/Heap.pia) `typed` and a directory of its leases from `take_leases`, each segment `1 << bits` elements, so element i is a shift and a mask away, `get g i` and `put g i x`. `grow` adds a segment, and when the directory is full takes one twice as long and moves the leases into it, so no element is ever copied and an index stays good while the array grows; `shrink` gives the highest segment back; `make a bits` takes the allocator once and `free` gives every segment and the directory back and closes it. `put` and `grow` say every other element keeps its value (`at`), and the directory's books are behind the opaque `whole`, so an importer's goals never unfold them |
| [`Pia.Mem.Rows`](../lib/Pia/Mem/Rows.pia) | Rows of eight elements on segments of 512 that never move ([#1075](https://github.com/pia-language/pia-lang/issues/1075)), the storage for moving the B+ tree's node pools onto 64-node segments: `rows t r` is a directory of segment leases, each a segment of 512 elements (64 rows of 8) or a hole, a zero-length lease, and a spec view `v` of every element, which `coupled` ties each present segment to. The blocks come from a `Freeing` allocator the caller passes to each operation that takes or gives one, not owned by the rows, so many rows can share one allocator (`owned g m`). `get` and `put` read and write an element, and `insert_row`, `erase_row`, `shift_up_row`, `shift_down_row` and `lower_row` run [`Pia.Mem.Map`](../lib/Pia/Mem/Map.pia)'s sorted-run kernels on a row; each says what it does to the view and keeps the directory's books (`same_books`, which `owned_kept` turns into `owned`). `make` takes a directory of one, `bump` holds one more segment, a hole, `install` fills a hole with a fresh segment, `vacate` gives one back, `widen` moves every lease to a directory twice as long, and `pop`, `drain` and `free` give segments and the directory back, saying which blocks of the allocator that frees |
| [`Pia.Mem.OptRows`](../lib/Pia/Mem/OptRows.pia) | Rows that may be absent ([#1075](https://github.com/pia-language/pia-lang/issues/1075)): `orows t r` is a `Pia.Mem.Rows` store inside an option and a spec view `v` that stands for its elements either way, so the B+ tree's value rows can be left out for a keys-only set and its kernels still state what they do to the values. `get` needs the rows (`some`); `put`, `copy`, `shift_up_row` and `shift_down_row` write the rows when they are there and the view either way, with Rows' contracts on `v`; `of_rows` wraps a Rows store and `none` makes an empty one (`none_ok` states what it is) |
| [`Pia.Mem.Never`](../lib/Pia/Mem/Never.pia) | An allocator that never lends a block ([#1075](https://github.com/pia-language/pia-lang/issues/1075)): `never t r` meets `Pia.Mem.Pool.Freeing`, its `take` and `take_leases` always return OutOfMemory and no block of it is ever live, so `give` cannot be called. A container generic over an allocator holds one for storage it keeps none of, as a keys-only B+ tree set does for its value rows |
| [`Pia.Mem.Cells`](../lib/Pia/Mem/Cells.pia) | One element per node on segments of 64 that never move ([#1075](https://github.com/pia-language/pia-lang/issues/1075)), the B+ tree's per-node fields (count, parent, bounds, liveness) beside its rows in `Pia.Mem.Rows`: node n is offset `n & 63` of segment `n >> 6`, so segment j holds the nodes whose rows are in Rows' segment j, and both give a segment back when its 64 nodes are dead. `cells t r` is a directory of segment leases, each a segment of 64 or a hole, and a spec view `v` of every element, which `coupled` ties each present segment to; the blocks come from a `Freeing` allocator the caller passes in (`owned g m`). `get`, `put`, `make`, `bump`, `install`, `vacate`, `widen`, `pop`, `drain` and `free` have Rows' names and contracts, and `put` keeps the books (`same_books`, which `owned_kept` turns into `owned`) |
| [`Pia.Mem.BtreePools`](../lib/Pia/Mem/BtreePools.pia) | The B+ tree's leaf and inner node pools on `Pia.Mem.Rows` and `Pia.Mem.Cells` ([#1075](https://github.com/pia-language/pia-lang/issues/1075)): node n's 8-wide fields (keys, values, separators, children) are its row in a Rows store and its one-wide fields (count, parent, bounds, liveness) its element of a Cells store, all in segment n / 64, so a segment of every store of a pool comes and goes together. `alloc_leaf` and `alloc_inner` take a free node of the lowest segment with one, making the next segment present in every store when all are full, and on OutOfMemory leave the pool as it was; `release_leaf` and `release_inner` free a node, and give its segment of every store back to the allocators when it was the last live node there (`ok_gone_leaf`). The allocators are the map's, one per element type, passed to each call. The invariant `ok` is opaque; `ok_leaf`, `ok_inner` and `ok_coupled` open what a kernel reads and writes, and `ok_kept` carries `ok` across its writes. What each operation keeps of the other stores is an opaque bundle (`lkept`, `nsame` and the like) that `_open` lemmas unpack, so an importer's goals carry no quantifier it does not ask for. An importer proves only `make`'s small step at its own types (the zero views it hands to `make_on`); the rest is proved once |
| [`Pia.Mem.BtreeNodes`](../lib/Pia/Mem/BtreeNodes.pia) | The first of the B+ tree's kernels moved onto `Pia.Mem.BtreePools` ([#1075](https://github.com/pia-language/pia-lang/issues/1075)), beside the flat ones until the map switches over: `child` and `seek` go down from a node to the leaf for a key, and `leaf_put` puts a key and value in a leaf with room. Each takes the pools whole under `ok`, reads a node through `Pia.Mem.Rows.at` and `Pia.Mem.Cells.get`, and is stated with [`Pia.Mem.Btree`](../lib/Pia/Mem/Btree.pia)'s invariant and model over the pools' flat views (`shaped`, `routed`, `leaves_fine`, `holds`), proved once for every ordered key type and every allocator. |
| [`Pia.Mem.BtreeNodeGrow`](../lib/Pia/Mem/BtreeNodeGrow.pia) | [`Pia.Mem.BtreeGrow`](../lib/Pia/Mem/BtreeGrow.pia)'s kernels over the segmented pools ([#1075](https://github.com/pia-language/pia-lang/issues/1075)): `grow_root`, a new root above a full one, and `inner_split`, an internal node split in two. The new node is taken from its pool by the caller, and each kernel takes the tree's live flags from before it was (`but`) and proves BtreeGrow's facts across the split, keeping the pools' `ok`. |
| [`Pia.Mem.BtreeNodePair`](../lib/Pia/Mem/BtreeNodePair.pia) | Value frames for the kernels over the segmented pools ([#1230](https://github.com/pia-language/pia-lang/issues/1230)): `kv p0 p` says two pools' leaves hold the same key-value pairs and `kv_but p0 p x` the same but for x's, so writing one key provably leaves every other key's value alone (`kv_maps`, `kvb_maps`). |
| [`Pia.Mem.BtreeNodeInsert`](../lib/Pia/Mem/BtreeNodeInsert.pia) | [`Pia.Mem.BtreeInsert`](../lib/Pia/Mem/BtreeInsert.pia)'s top-down insert over the segmented pools ([#1075](https://github.com/pia-language/pia-lang/issues/1075)): `pool_insert` puts a key and value in the tree, splitting each full node on the way down. A split takes its new node from the pool, so the allocators are passed in; when a pool runs out part way down, the insert returns Err with the tree valid and holding the same keys. It changes no key-value pair but x's (`kv_but`), and on Err none (`kv`). |
| [`Pia.Mem.BtreeNodeRebalance`](../lib/Pia/Mem/BtreeNodeRebalance.pia) | [`Pia.Mem.BtreeRebalance`](../lib/Pia/Mem/BtreeRebalance.pia)'s leaf rebalancing over the segmented pools ([#1075](https://github.com/pia-language/pia-lang/issues/1075)): `route_borrow_right` and `route_borrow_left` move a key and its value between two neighbouring leaves and move the separator between them; `route_merge` merges two leaves that fit in one and gives the emptied leaf back to its pool. Each keeps the pools' `ok`, the tree's invariant and its keys. |
| [`Pia.Mem.BtreeNodeInner`](../lib/Pia/Mem/BtreeNodeInner.pia) | [`Pia.Mem.BtreeInner`](../lib/Pia/Mem/BtreeInner.pia)'s internal-node rebalancing over the segmented pools ([#1075](https://github.com/pia-language/pia-lang/issues/1075)): `inner_borrow_right` and `inner_borrow_left` move a child, with the separator above it, between two neighbouring internal nodes and move the parent's separator between them; `inner_merge` merges two internal nodes that fit in one, has the moved children name their new parent, and gives the emptied node back to its pool. Each keeps the pools' `ok`, the tree's invariant and its keys. |
| [`Pia.Mem.BtreeNodeErase`](../lib/Pia/Mem/BtreeNodeErase.pia) | [`Pia.Mem.BtreeErase`](../lib/Pia/Mem/BtreeErase.pia)'s erase over the segmented pools ([#1075](https://github.com/pia-language/pia-lang/issues/1075)): it goes down to the key's leaf as a lookup does and takes the key out; a leaf left under half full then borrows from a sibling or merges with it, a parent that merge leaves under half full is fixed again from the root, and a root left with one child gives way to it. Merges and the collapse give the emptied leaves and internal nodes back to their pools. `pool_erase` keeps the pools' `ok` and the tree, and says which keys the tree holds after. |
| [`Pia.Mem.BtreeNodeWalk`](../lib/Pia/Mem/BtreeNodeWalk.pia) | [`Pia.Mem.BtreeWalk`](../lib/Pia/Mem/BtreeWalk.pia)'s ordered walks over the segmented pools ([#1075](https://github.com/pia-language/pia-lang/issues/1075)), reading only: `pool_next` and `pool_prev` (the slot of the least key above x, the greatest below), `pool_succ` (the next key after a live slot), and `pool_first` and `pool_last`, which go down the leftmost and rightmost spine instead of scanning every slot. Each states BtreeWalk's facts over the pools' views. |
| [`Pia.Mem.BtreeNodeRange`](../lib/Pia/Mem/BtreeNodeRange.pia) | [`Pia.Mem.BtreeRange`](../lib/Pia/Mem/BtreeRange.pia)'s range walks over the segmented pools ([#1075](https://github.com/pia-language/pia-lang/issues/1075)), reading only: `pool_ceil` (C++ `lower_bound`) and `pool_range`, which writes the keys in [lo, hi) to a buffer in increasing order and, when it does not fill it, writes every such key. |
| [`Pia.Mem.RbTree`](../lib/Pia/Mem/RbTree.pia) | The red-black tree over [`Pia.Mem.Segments`](../lib/Pia/Mem/Segments.pia) ([ADR 0116](adr/0116-red-black-tree-map-on-segmented-storage.md), section 3), the tree under the coming red-black tree map, in layers that each import the ones below through their interfaces. `tree k v r` keeps one entry per node, its nodes `cell`s in the segments, indexed by `u32`, and, in spec state, `node`s with a key range and a black height; its invariant `ok` (search-tree order by per-node ranges, as the B+ tree's, no red node with a red child, equal black heights, parent links) and model `holds` are here, with `find`. [`Pia.Mem.RbLink`](../lib/Pia/Mem/RbLink.pia) links a red leaf and keeps a free list of dead nodes per segment (`fl`) and unique keys `uniq`; [`Pia.Mem.RbRotate`](../lib/Pia/Mem/RbRotate.pia) is the theory of the insert's recolourings and rotations, and [`Pia.Mem.RbInsert`](../lib/Pia/Mem/RbInsert.pia) the fix-up and `insert`, which takes a node from the lowest segment with a free one before growing the segments, keeping a live count per segment, writes over an equivalent key's value, and keeps `len` the count of live nodes. [`Pia.Mem.RbDeficit`](../lib/Pia/Mem/RbDeficit.pia) is a tree one black short on one side, the state an erase's fix-up works in, [`Pia.Mem.RbCases`](../lib/Pia/Mem/RbCases.pia) the four cases of RB-DELETE-FIXUP, and [`Pia.Mem.RbFix`](../lib/Pia/Mem/RbFix.pia) writes them (`erase_fix`); [`Pia.Mem.RbSnip`](../lib/Pia/Mem/RbSnip.pia) snips a node with at most one child, [`Pia.Mem.RbRename`](../lib/Pia/Mem/RbRename.pia) puts the successor in the place of a node with two, and [`Pia.Mem.RbErase`](../lib/Pia/Mem/RbErase.pia) is `erase`, which puts the erased node on its segment's free list and gives every empty segment at the top back to the heap, keeping at least one. Every kernel is proved once for every ordered key type and every value type; `insert` and `erase` are proved at each instance (`tests/std/rb_tree_edges.pia`, `rb_tree_erase_edges.pia`, `rb_tree_cycle_edges.pia`) |
| [`Pia.Mem.SparseHash`](../lib/Pia/Mem/SparseHash.pia) | Sparse unordered maps and sets over `Hash` ([ADR 0092](adr/0092-maps-and-sets.md), step 6), Google's `sparse_hash_map` laid out flat: `flat_sparse_hash_map k v ka va wa ua ca r` and `flat_sparse_hash_set k ka va wa ua ca r`. Slots come in groups of 64, each a bitmap of its full slots and a block of a [`Pia.Mem.Slab`](../lib/Pia/Mem/Slab.pia) holding just those entries, packed by rank, so an empty slot costs about a bit. The map takes five `Freeing` allocators once, in `with_capacity` (keys, values, `u64` bitmaps, `u32` block ids and the slab's bytes), by default [`Pia.Mem.Heap`](../lib/Pia/Mem/Heap.pia) `typed`s, and owns its table and its slab, built from their leases; it grows by building both larger and giving the old leases back, and `free` gives every lease back and ends the allocators, while `reclaim` gives every lease back and returns the allocators, ready, for the next map's `with_capacity`, so a program that makes and frees many maps makes its heaps once. `with_capacity`, `size`, `contains`, `get`, `insert`, `erase`, `take`, `consume`, `move`, `update m k { val = v }` and `update m k { key = k2; val = v }`, `swap` and `free`. `let e = entry m k ?` upserts in one search, as for `flat_hash_map`: it finds `k`'s slot, or the empty slot where `k` goes, and before it returns makes sure the write cannot fail, growing the table, and checking that `k`'s group's block has a free slot or that the slab can give the next class's block (`Pia.Mem.Slab.reserve`, which takes no block), so `e <- v` writes or inserts and cannot fail. `let e, inserted = insert m k v ?` gives `k`'s `spot` and whether it added `k`, and `e <- w`, which calls `put_at m k e w`, writes `w` there with no second search. `m.[k]` reads a value, `m.[k] <- v` writes it in place, and `let r = m.[k]` lends a `ref` that reads through and is written with `r <- v`, all with one search, as for `flat_hash_map`; a set's `s.[x]` is read-only. A group's block grows in its size class and moves to the next class when full, giving the old one back; an erase shifts keys back with no tombstone and never allocates, and a group that empties gives its block back. A search wraps from the last slot to the first, and the table grows at three quarters' load, once, to twice its buckets, so an insert never grows twice. The table and its slab keep the capacity they grew to, as C++'s containers do, until `compact m ?` (or `compact s ?` for a set) moves the entries into the fewest buckets and spans they need and gives the old ones back ([#1075](https://github.com/pia-language/pia-lang/issues/1075)). A failed allocation leaves every key where it was. Each operation states what it does to the map's key-value pairs through one opaque fact each: growth and `entry` keep every pair (`same_pairs`), `insert` adds `k`'s (`put_pairs`), `erase`, `take`, `consume` and `move` cut exactly `k`'s (`cut_pairs`), and `e <- v`, `set` and `update` replace it (`set_pairs`), so code built on the map, such as a node map keeping ids in it, reasons about pairs without reopening the table. Every operation states its cost ([ADR 0062](adr/0062-cost-bounds-in-contracts.md#amendment-2026-12-10-key-weights)), so an importer imports `Pia.Math.Cost.Scan` too: a search costs a hash and at most one step of `1 + cost of same` per entry, since a probe steps only over full slots (`sadd (scan (m.len + 1) (cw m.t.kl.slot x)) (hc x)` iterations); a rebuild costs one pass over the old and new tables plus one placement per entry, through `heft`, what hashing every stored key costs, which a rebuild keeps; `insert` and `entry` cost a search, at most two rebuilds when the table grows (the second into a slab twice the size) and one more when the slab fills, and a search for the empty slot that hashes `x` and compares no key; `erase` and `take` cost a search and the backward shift that closes the gap, at most one step per stored key; `compact` at most 48 rebuilds. Blocks are proved live and pairwise apart, and the set is the map with a byte per slot until buffers of `unit` take no space ([#828](https://github.com/pia-language/pia-lang/issues/828), 0.2.0) `empty<k, v>` (and `empty<k>` for a set) makes one on its element types' default heaps, `Pia.Mem.Heap.global`. Both refine `Pia.Theory.Assoc` as the dense tables do, so they meet `HashedAssociative` and `HashedSet`. |
| [`Pia.Mem.NodeSparse`](../lib/Pia/Mem/NodeSparse.pia) | The node sparse unordered maps and sets ([ADR 0092](adr/0092-maps-and-sets.md), step 6): `sparse_hash_map k v ka va ia wa ua ca r` and `sparse_hash_set k ka va ia wa ua ca r`, Google's `sparse_hash_map` and `sparse_hash_set` whose entries never move while they are in the map. The table is a [`Pia.Mem.SparseHash`](../lib/Pia/Mem/SparseHash.pia) sparse table from keys to entry ids; each entry is a key and a value at its id in a [`Pia.Mem.Nodes`](../lib/Pia/Mem/Nodes.pia) store, on segments of 64 entries, and an erase that empties a segment gives its blocks back to the allocators at once ([#1075](https://github.com/pia-language/pia-lang/issues/1075)), while the table keeps its buckets, as a flat table does. Growing the table moves keys and ids, never an entry. Six `Freeing` allocators (keys, values, `u32` ids, bitmap words, block ids and slab bytes; a set's values are unused bytes), by default [`Pia.Mem.Heap`](../lib/Pia/Mem/Heap.pia) `typed`s, are taken once, by move, by `with_capacity`; the store owns the first three and holds the table's keys and ids, and `free` gives every lease back and closes them. An element passed in must hold nothing (`holding x = false`, true of every number), as for the flat tables. The model is `holds` and, for the map, `binds` (x's key is paired with an entry whose value is y). Map: `with_capacity`, `size`, `contains`, `get`, `insert` (`let e, inserted = insert m k v ?`), `put`, `entry` and `put_at` (`let e = entry m k ?` then `e <- v`, which cannot fail), `erase`, `take`, `consume` and `free`; set: `with_capacity`, `size`, `contains`, `insert`, `erase` and `free`. The table's operations say what they do to its pairs (`same_pairs`, `put_pairs`, `cut_pairs`); the node theory, `linked`, is carried across those relations once for every `Hash` key type, and the records see it only through the opaque `shaped`, so every record function is proved once too, not at each instance. Every operation states its cost ([ADR 0062](adr/0062-cost-bounds-in-contracts.md#amendment-2026-12-10-key-weights)), as `Pia.Mem.SparseHash`'s do, so an importer imports `Pia.Math.Cost.Scan` too: a search costs a hash and one step of `1 + cost of same` per entry; `insert` and `entry` cost a search, at most two rebuilds when the table grows and one more when the slab fills, each through `heft`, what hashing every stored key costs, plus the node store's `prepare`; `erase`, `take` and `consume` cost a search, the backward shift and the store's `remove`. Walks, `find`, indexing, `update`, `retain`, `extend` and the set operators follow `empty<k, v>` (and `empty<k>` for a set) makes one on its element types' default heaps, `Pia.Mem.Heap.global`. Both refine `Pia.Theory.Assoc` as the dense tables do, so they meet `HashedAssociative` and `HashedSet`. |
| [`Pia.Mem.BtreeMap`](../lib/Pia/Mem/BtreeMap.pia) | Ordered maps and sets as B+ trees ([ADR 0092](adr/0092-maps-and-sets.md), step 2): `btree_map k v ka va ua za ba r` and `btree_set k ka ua za ba r`, C++'s `std::map` and `std::set`, over the segmented node pools of [`Pia.Mem.BtreePools`](../lib/Pia/Mem/BtreePools.pia) (nodes of eight keys, every store on segments of 64 nodes that never move, [#1075](https://github.com/pia-language/pia-lang/issues/1075)), each store from a `Freeing` allocator of its element type, taken once when the map is made, by default a [`Pia.Mem.Heap`](../lib/Pia/Mem/Heap.pia) `typed`; `empty<k, v>` (and `empty<k>` for a set) makes one on its element types' default heaps, a `Pia.Mem.Heap.global` handle for each of the key, value, `u32`, `usize` and `bool` stores, so every store still gives its segments back and `free` closes the handles; `with_capacity`, `size`, `contains`, `get`, `insert`, which gives the key's `spot` and whether it was new, so that `let e, inserted = insert m k v ? in e <- w` writes through `put_at` with no second search, as the hash maps' does, `assign`, `erase`, `from_entries`, `from_keys` and `free`, which gives every node back, and `reclaim`, which gives every node back and returns the allocators, ready, for the next map's `with_capacity`, so a program that makes and frees many maps makes its heaps once. A split takes its node from the pools, which open a segment of every store when theirs are full, and a merge gives its node back; a segment with no live node goes back to its allocator, and the last key erased gives the root leaf back, so an emptied map holds no segment. Its invariant is opaque to callers (`valid_core`, and `valid`, which adds the value rows), so their goals see only the model and not the pools. The map refines the ordered-map theory [`Pia.Theory.Sorted`](../lib/Pia/Theory/Sorted.pia) ([#1087](https://github.com/pia-language/pia-lang/issues/1087)): `view m` is the map as a theory map, a spec-only field the writers keep, and the opaque `agree m` says the nodes hold exactly that view, with `len` its size unless it saturated (`agree_at m x` takes it apart at a key). `make`, `empty` and `make_with` give a map that agrees with `Sorted.empty`; while a map agrees, `insert`, `assign`, `place`, `put_at` and a walk's `e.value <- y` put to its view and `erase` deletes from it, and every other writer (`extend`, `extend_where`, `reserve`, `move`, `splice`) keeps it agreeing, as `with_capacity` and `from_entries` start it, and `agree_at` ties what `get`, `contains` and `size` give to the view at a key (kept out of their own contracts, where theory facts slowed every caller's goals), so a client proves through Sorted's laws (`tests/std/btree_map_values.pia`, `viewed`). Lookups state their costs ([#711](https://github.com/pia-language/pia-lang/issues/711), [ADR 0062](adr/0062-cost-bounds-in-contracts.md)): `find`, `get`, `contains` and the set's `contains` cost a few calls plus, per level of `depth m` (the root's height, 0 when empty), eight compares of the key with a separator, then eight with the leaf's keys, each compare as dear as `cost of less` on the keys the search meets (`Pia.Math.Cost.scan` and `runs`), so an importer imports `Pia.Math.Cost.Scan` (rule `btree-imports-cost`). An insert walks down once from the root, splitting each full node it meets, so a split never climbs back; a failed allocation leaves every key where it was. The invariant (every node routes each key of its range to one child, children one lower, leaves sorted in disjoint ranges) and the model (`holds`) are spec functions over the pools in [`Pia.Mem.Btree`](../lib/Pia/Mem/Btree.pia); the split and insert kernels, in `Pia.Mem.BtreeSplit`, `Pia.Mem.BtreeGrow` and `Pia.Mem.BtreeInsert`, are proved once for every ordered key type, and so are `Pia.Mem.BtreeErase`'s, which go down from the root once, fixing each child under half full before stepping into it: a leaf takes a key from a sibling under the same parent, or merges with it when both fit in one leaf, and the parent's separators follow ([`Pia.Mem.BtreeRebalance`](../lib/Pia/Mem/BtreeRebalance.pia)); an internal node does the same with a sibling ([`Pia.Mem.BtreeInner`](../lib/Pia/Mem/BtreeInner.pia)). `next m x` and `prev m x` give the least key above x and the greatest below it, and `first m` and `last m` the ends, each an `option k` stated over the model ([`Pia.Mem.BtreeWalk`](../lib/Pia/Mem/BtreeWalk.pia)); leaves have no sibling links, so each step goes down from the root. `for e in m` walks every entry in key order (ADR 0105): its cursor is a slot, and each step looks in its leaf first, going down from the root only between leaves. `for e in m.[lo .. hi]` walks the entries with keys from `lo` up to, not including, `hi`: it starts at the least key not less than `lo` (C++'s `lower_bound`) and stops at the first key not less than `hi`, and each `e.key` is proved to be in that range. Either end may be left open: `m.[lo ..]` runs to the last key, `m.[.. hi]` starts at the first, and `m.[..]` is every entry; a set walks `s.[lo .. hi]`, `s.[lo ..]` and `s.[.. hi]` the same way. `keys_in m lo hi dst` writes the keys from `lo` up to, not including, `hi` to the front of `dst` in order and returns how many, proved sorted and, when fewer than `len dst`, complete ([`Pia.Mem.BtreeRange`](../lib/Pia/Mem/BtreeRange.pia)). A root left with one child gives way to it, so an erase leaves the tree no taller than its keys need. A set is walked by `for x in s` in key order, and its operators are merge walks with no view value ([ADR 0105](adr/0105-ranges-walks-and-set-operators.md), section 4): `for x in a & b`, `a - b`, `a | b` and `a ^ b` step through both sets' keys in order, allocating nothing, and each key is proved to be one of the operation's. Maps have the same operators by key: `for e in a & b` visits the entries whose keys both maps have, and values fold from left to right, so where both have a key the entry is b's. `extend s src ?` inserts every key (or entry) of `src` that `s` lacks, and `extend s (a | b) ?` builds an operation into `s`; each is proved to give exactly the operation's keys when it succeeds and to keep every key `s` had either way. `m.[lo .. hi] ~> d` moves the entries with keys from `lo` up to, not including, `hi` out of `m` and into `d` (the prelude's `move m lo hi d`; where `d` has a key, it takes `m`'s entry). It allocates nothing and cannot fail, so it requires room in `d`: `reserve d n ?` makes room for `n` more inserts, and `count m lo hi` gives how many keys the range holds, walking only those, so `reserve d (count m lo hi) ?` then `m.[lo .. hi] ~> d` is proved to move exactly the range's keys. `splice m.[lo .. hi] d ?` does both: it reserves and moves, and when there is no room to be had it gives `Err` with neither map's keys changed. The room is proved linear in `n`: each insert raises the first free node, the root's height and a potential (each internal node's degree above four) by at most one together, so `spare d n` holds `n` free leaves and that budget of nodes. hi]` and the set operators' merge walks, with `BtreeMap`'s contracts. Every writer also keeps every other key's value (`insert`, `assign`, `place`, `put_at` and `erase`, [#1230](https://github.com/pia-language/pia-lang/issues/1230)), `insert` of a key the map has keeps every value, `extend` keeps the value of each key the map had, `from_entries` gives each key its first entry's value, `move` and `splice` (`reserve d n ?`, then `m.[lo .. hi] ~> d`, which cannot fail) carry each moved key's value into `d` and keep every other key's value in both maps, and `get` gives the only value the map has for its key, so after `insert a 1; insert b 2` a `get a` is `Some 1`. The keys-only set, in the same module ([#1075](https://github.com/pia-language/pia-lang/issues/1075)): `btree_set k ka ua za ba r` holds the map at `bool` values whose value rows are absent (`has_vals` false) and whose value allocator is a [`Pia.Mem.Never`](../lib/Pia/Mem/Never.pia), which lends nothing, so the set keeps no value storage. Its four allocators are taken once, when it is made; `valid` is the map's `valid_core`. The set refines `Pia.Theory.Sorted` too and meets `Pia.Mem.Map.OrderedSet`: `view s` is the map's view, each key put to `true`, and `agree s` is the map's `key_agree`, keys and count with no value rows; `make`, `empty`, `with_capacity` and `from_keys` start it agreeing, `insert` puts to the view, `erase` deletes from it, and `contains` and `size` give the view's `has` and `size` while it agrees (`tests/std/map_theory.pia`, `run_bset`). `make`, `with_capacity` (with `spare`: that many inserts cannot fail), `from_keys`, `size`, `contains`, `insert`, `place`, `erase`, `next`, `prev`, `first`, `last`, `keys_in`, `for x in s`, the set operators' walks (`for x in a & b` and the rest), `extend` (union and set operations, walking the sources' keys only), `free`, `reclaim` and `close_set_allocators`. Proved once for every ordered key type and every allocator, but `make`, `with_capacity` and `from_keys`, which only make the zero views and call their generic `_on` forms |

A flat map holds its keys and its values in two blocks, each a lease from a `Pia.Mem.Pool.Freeing` allocator of its element type, and every growth returns `result _ oom`. Here each allocator is a `Pia.Mem.Heap.typed` over its own heap, made with `make` from a space of mapped pages and turned into a lender of one element type with `of_heap`. The map takes them once, by move, when it is made; a growth takes new blocks and gives the old ones back, and `free m` gives both blocks back and closes the allocators, while `reclaim m` gives them back and returns the allocators, ready, for the next map. A heap is `@linear`, so each one made must be closed or moved on every path. Its keys and values hold nothing (`holding x = false`, true of every number), so an erase has nothing to give back. Its contracts are stated over its keys with `has`, so a caller proves what it holds with no lemma of its own: after three inserts and an erase, the keys that stayed are there and the erased one is not. A key is compared by equivalence under `Ord`, as `std::map` does.

Its importer builds the interfaces it names first, the heap's and the modules under it included:

```console
$ piac --emit=interface -o . lib/Pia/Core/Order.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Core/Option.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/Alloc.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/Blocks.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/Pool.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/Release.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/Slab.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Sys/Gen/arm64_macos.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Pages.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Spans.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Tiers.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Heap.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/Map.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Theory/Assoc.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Theory/Sorted.pia
```

<!-- example: grows.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Core.Order.Ops
import Pia.Core.Option.Optional
import Pia.Mem.Alloc.Allocators
import Pia.Mem.Blocks.Protocol
import Pia.Mem.Pool.Pools
import Pia.Mem.Release.Releases
import Pia.Mem.Slab.Slabs
import Pia.Sys.Pages.Pages
import Pia.Mem.Heap.Heaps
import Pia.Mem.Map.Maps

let grows (r : region) (sp : borrowed inout mutable Pia.Sys.Pages.space r) : result unit Pia.Mem.Alloc.oom =
  match Pia.Mem.Heap.make sp 1 1 1 1 with
  | Err e -> Err e
  | Ok hk ->
  match Pia.Mem.Heap.make sp 1 1 1 1 with
  | Err e -> (Pia.Mem.Heap.close hk; Err e)
  | Ok hv ->
  let m : mutable Pia.Mem.Map.flat_map u16 u8 (Pia.Mem.Heap.typed u16 r) (Pia.Mem.Heap.typed u8 r) r =
    Pia.Mem.Map.with_capacity<u16, u8> (Pia.Mem.Heap.of_heap<u16> hk) (Pia.Mem.Heap.of_heap<u8> hv) 1? in
  defer Pia.Mem.Map.free m;
  let _, a = Pia.Mem.Map.insert m 20 2? in
  assert a && Pia.Mem.Map.size m = 1;
  let _, b = Pia.Mem.Map.insert m 10 1? in
  assert b && Pia.Mem.Map.size m = 2;
  let _, c = Pia.Mem.Map.insert m 30 3? in
  assert c && Pia.Mem.Map.size m = 3;
  assert Pia.Mem.Map.contains m 10 && Pia.Mem.Map.contains m 20 && Pia.Mem.Map.contains m 30;
  assert Pia.Mem.Map.contains m 15 = false;
  let d = Pia.Mem.Map.erase m 10 in
  assert d && Pia.Mem.Map.size m = 2;
  assert Pia.Mem.Map.contains m 10 = false && Pia.Mem.Map.contains m 20 && Pia.Mem.Map.contains m 30;
  Ok ()
```

Code generic over any map takes `(c : type where Pia.Mem.Map.Map c k v)` and calls `insert`, `contains` and `erase` through the concept, so it runs on every container that meets it.

A flat hash map is used the same way, with a third allocator for its tags, a byte per slot. Its model is `stored`, a key in a full slot `same` as the one asked for, under `Hash`'s `Eq`, whose law makes equal keys hash alike; that law is what lets a search that meets an empty slot prove the key is absent. Its allocators free: each is a `Freeing` instance, here a `Pia.Mem.Heap.typed` over its own heap, made with `make` from a space of mapped pages and turned into a lender of one element type with `of_heap`. The map takes them once, by move, when it is made, holds each table as a lease from one of them, gives the old leases back when it grows, and `free m` gives its leases back and closes the allocators. A heap is `@linear`, so each one made must be closed or moved on every path: when a later `make` fails, the ones before it are closed. Its importer also builds the interfaces of `Pia.Core.Hash`, `Pia.Math.Cost`, whose `scan` its cost bounds are written with, and its own (the heap's are built above):

```console
$ piac --emit=interface -o . lib/Pia/Core/Hash.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Math/Cost.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/HashMap.pia
```

<!-- example: hashes.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Core.Order.Ops
import Pia.Core.Option.Optional
import Pia.Core.Hash.Hash
import Pia.Mem.Alloc.Allocators
import Pia.Mem.Map.Maps
import Pia.Mem.Blocks.Protocol
import Pia.Mem.Pool.Pools
import Pia.Mem.Release.Releases
import Pia.Mem.Slab.Slabs
import Pia.Sys.Pages.Pages
import Pia.Mem.Heap.Heaps
import Pia.Math.Cost.Scan
import Pia.Mem.HashMap.HashMaps

let hashes (r : region) (sp : borrowed inout mutable Pia.Sys.Pages.space r) : result unit Pia.Mem.Alloc.oom =
  match Pia.Mem.Heap.make sp 1 1 1 1 with
  | Err e -> Err e
  | Ok hk ->
  match Pia.Mem.Heap.make sp 1 1 1 1 with
  | Err e -> (Pia.Mem.Heap.close hk; Err e)
  | Ok hv ->
  match Pia.Mem.Heap.make sp 1 1 1 1 with
  | Err e -> (Pia.Mem.Heap.close hk; Pia.Mem.Heap.close hv; Err e)
  | Ok hg ->
  let m : mutable Pia.Mem.HashMap.flat_hash_map u16 u8 (Pia.Mem.Heap.typed u16 r) (Pia.Mem.Heap.typed u8 r) (Pia.Mem.Heap.typed u8 r) =
    Pia.Mem.HashMap.with_capacity<u16, u8> (Pia.Mem.Heap.of_heap<u16> hk) (Pia.Mem.Heap.of_heap<u8> hv) (Pia.Mem.Heap.of_heap<u8> hg) 4? in
  defer Pia.Mem.HashMap.free m;
  let _, a = Pia.Mem.HashMap.insert m 20 2? in
  let _, b = Pia.Mem.HashMap.insert m 10 1? in
  let c, added = Pia.Mem.HashMap.insert m 20 9? in
  assert a && b && added = false && Pia.Mem.HashMap.size m = 2;
  c <- 4;
  assert m.[20] = 4;
  assert Pia.Mem.HashMap.contains m 10 && Pia.Mem.HashMap.contains m 20 && Pia.Mem.HashMap.contains m 15 = false;
  let d = Pia.Mem.HashMap.erase m 10 in
  assert d && Pia.Mem.HashMap.size m = 1 && Pia.Mem.HashMap.contains m 10 = false && Pia.Mem.HashMap.contains m 20;
  m.[20] <- 5;
  let r = m.[20] in
  r <- r + 1;
  assert m.[20] = 6;
  let e = Pia.Mem.HashMap.entry m 30? in
  (if e.found then e <- e / 2 else e <- 3);
  assert m.[30] < 128;
  Ok ()
```

A key the map is proved to hold is indexed like a slice's position ([ADR 0103](adr/0103-loans-end-at-writes-unless-kept.md), section 4). `m.[k]` reads its value in one search, `m.[k] <- v` writes it in place, and `let r = m.[k]` lends a `ref`, a handle on the value in its slot. `r` reads through to the value wherever a `u8` is wanted, and `r <- v` writes the slot with no second search. A key that may be missing goes through `find`, whose `option` makes the miss explicit. A set indexes read-only: `s.[x]` is the stored element the same as `x`, since writing an element would change its hash and so its slot.

A search costs what the map holds, not how big its table is. `contains`, `get`, `find` and `index` state `costs iterations <= sadd (scan m.len (cw m.keys.slot x)) (hc x)` and `costs calls <= sadd (scan m.len (cw m.keys.slot x)) (sadd 4 (hc x))`: hashing `x`, which costs `hc x = cost of hash x`, then at most one step per entry, since a probe only steps over full slots, each bounded by `cw ks x`, the most comparing `x` with a stored key costs ([ADR 0128](adr/0128-dependent-types-checked-by-z3.md), rung A). A caller's own bound adds these up.

Inserts and erases are bounded too, in the map's own terms. `heft ks tags z e lo hi` is what hashing every stored key of the table costs, one call and `cost of hash` of the key each (with `e` more per entry, and `z` per empty slot), and `drops ks vs tags lo hi` is what giving back every entry's key and value costs, `cost of release` of each; a set's is `kdrops`. `rebuild` costs one pass over the new table plus one placement per entry, `sadd nb (heft ... 1 m.len ...)` steps and `sadd 102 (heft ... 0 4 ...)` calls. `insert` and `entry` cost a search, at most one such rebuild when the table is full (`room` grows it once, to twice its buckets), and hashing `x` again to place it. `erase` and `take` cost a search, giving back what the entry held, which is at most `drops` of the whole table, and the backward shift that closes the gap, at most one step per stored key: linear probing's worst case is a run as long as the table's entries, and the bound says so rather than an average. Each bound is a `sadd` chain in the order the work happens, so a caller's own bound adds them up the same way ([ADR 0062](adr/0062-cost-bounds-in-contracts.md)).

A key that may or may not be there is upserted in one search with `entry`. `let e = entry m k ?` finds `k`'s slot, or makes room for it, growing the table if it must, so its one failure is at the `?`. `e.found` says which. Where `k` was found, `e` reads through to its value, and `e <- v` writes it; where it was not, `e <- v` inserts `k` with `v`, and cannot fail. Afterwards `m.[k]` needs no search to prove the key is there. `let e, inserted = insert m k v ?` gives the same `spot` and whether it added `k`; `k` is in its slot either way, so `e <- w` after it overwrites, as `c <- 4` does above. Testing `contains m k` and then searching again, with `m.[k]`, `insert` or `take`, is the `double_probe` lint.

`for e in m do ... done`, or `for e in all m`, walks every entry in slot order ([ADR 0105](adr/0105-ranges-walks-and-set-operators.md)). A map's `e` is a `Pia.Mem.Map.entry` with `e.key` and `e.value`, and a set's is the element. Each is proved to be one the container holds, so `m.[e.key]` needs no proof of its own, and the loop takes `invariant`s as any loop does; the cursor gives its measure.

A walk's source may be a pipeline: `for x in v |> filter p |> map g` passes each entry of `v` through the stages in the order written, inside the one loop, with no view value and nothing allocated ([ADR 0105](adr/0105-ranges-walks-and-set-operators.md), section 5). `filter p` runs the rest of the body only where `p` says yes, so the body knows it; `map g` gives the next stage `g`'s result. A lambda stage, `filter (let (e : entry u16 u8) => e.value > 2)`, is inlined, and a named function is called, its contract carrying the facts. `v` is a container, a key range `m.[lo .. hi]` or a set operation `a & b`, so `for x in a & b |> filter even` knows `x` is in both sets and even. A pipeline over a B+ tree key range is also consumed where it is written: `m.[lo .. hi] |> filter p |> count` is `count_where m lo hi p`, proved equal to `inside_where m lo hi p`, how many keys in the range `p` accepts, and `|> every q` and `|> any q` are `every m lo hi q'` and `any m lo hi q'`, proved to be `forall` and `exists` over the range's keys (a map's over its entries), with the filters and maps folded into the one predicate `q'`. `every` and `any` require the predicate to agree on equivalent keys, which every integer key meets. `extend s (m.[lo .. hi] |> filter p) ?` inserts into `s` the keys (a map's entries) of the range that the filters keep, calling `extend_where s m lo hi p`: on `Ok` `s` holds exactly what it held before plus those keys, and on `Err` it holds no key it did not hold before or the filters reject. Only filters may come before `extend`, since it inserts the range's own entries. `fold m lo hi f` combines `f` over the range's entries (a set's keys) in key order, from left to right, for any [`Pia.Exec`](../lib/Pia/Exec.pia) `Monoid`, and is proved equal to `fold_inside m lo hi f`, the fold the spec walks key by key with `least_in`, the next live key in order; the monoid need not commute, since the slots of a B+ tree are not in key order but the walk is. A walk over a B+ tree map may write each entry's value in place, `for e in m.[lo .. hi] invariant valid m do e.value <- e.value / 2 done`: the write is `put_item m c y` at the walk's cursor, which moves no key, and the walk lends `m` so nothing else in the body may change it. Pipelines that are values, passed to or returned from a function, come next.

A B-tree map takes five allocators, one for each element type of its pools' stores: keys, values, `u32` children and parents, `usize` counts and `bool` flags. Each is a `Freeing` instance, so the map gives back every node it took: here each is a `Pia.Mem.Heap.typed` over its own heap, made with `make` from a space of mapped pages and turned into lenders of one element type with `of_heap`. The map takes them once, by move, when it is made, and `free m` gives its nodes back and closes them. A heap is `@linear`, so each one made must be closed or moved on every path: when a later `make` fails, the ones before it are closed. Its importer builds the interfaces of the B-tree's own modules (the heap's are built above):

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Rows.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/OptRows.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Cells.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreePools.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/Btree.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/BtreeSplit.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/BtreeGrow.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/BtreeInsert.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/BtreeRebalance.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/BtreeInner.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/BtreeErase.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/BtreeWalk.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Mem/BtreeRange.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Exec.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodes.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeGrow.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodePair.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeInsert.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeRebalance.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeInner.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeErase.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeWalk.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeRange.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Never.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Theory/Sorted.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeMap.pia
```

<!-- example: btrees.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Core.Order.Ops
import Pia.Core.Option.Optional
import Pia.Mem.Alloc.Allocators
import Pia.Mem.Blocks.Protocol
import Pia.Mem.Pool.Pools
import Pia.Mem.Release.Releases
import Pia.Mem.Map.Maps
import Pia.Mem.Slab.Slabs
import Pia.Sys.Pages.Pages
import Pia.Mem.Heap.Heaps
import Pia.Mem.Rows.RowStore
import Pia.Mem.OptRows.OptRowStore
import Pia.Mem.Cells.CellStore
import Pia.Mem.BtreePools.BtreePoolStore
import Pia.Mem.Btree.Btrees
import Pia.Mem.BtreeSplit.Splits
import Pia.Mem.BtreeGrow.Grows
import Pia.Mem.BtreeInsert.Inserts
import Pia.Mem.BtreeRebalance.Rebalances
import Pia.Mem.BtreeInner.Inners
import Pia.Mem.BtreeErase.Erases
import Pia.Mem.BtreeWalk.Walks
import Pia.Mem.BtreeRange.Ranges
import Pia.Mem.BtreeNodes.BtreeNodeKernels
import Pia.Mem.BtreeNodeGrow.BtreeNodeGrows
import Pia.Mem.BtreeNodePair.BtreeNodePairs
import Pia.Mem.BtreeNodeInsert.BtreeNodeInserts
import Pia.Mem.BtreeNodeRebalance.BtreeNodeRebalances
import Pia.Mem.BtreeNodeInner.BtreeNodeInners
import Pia.Mem.BtreeNodeErase.BtreeNodeErases
import Pia.Mem.BtreeNodeWalk.BtreeNodeWalks
import Pia.Mem.BtreeNodeRange.BtreeNodeRanges
import Pia.Mem.Never.Nevers
import Pia.Mem.BtreeMap.BtreeMaps

let btrees (r : region) (sp : borrowed inout mutable Pia.Sys.Pages.space r) : result unit Pia.Mem.Alloc.oom =
  match Pia.Mem.Heap.make sp 1 1 1 1 with
  | Err e -> Err e
  | Ok hk ->
  match Pia.Mem.Heap.make sp 1 1 1 1 with
  | Err e -> (Pia.Mem.Heap.close hk; Err e)
  | Ok hv ->
  match Pia.Mem.Heap.make sp 1 1 1 1 with
  | Err e -> (Pia.Mem.Heap.close hk; Pia.Mem.Heap.close hv; Err e)
  | Ok hu ->
  match Pia.Mem.Heap.make sp 1 1 1 1 with
  | Err e -> (Pia.Mem.Heap.close hk; Pia.Mem.Heap.close hv; Pia.Mem.Heap.close hu; Err e)
  | Ok hz ->
  match Pia.Mem.Heap.make sp 1 1 1 1 with
  | Err e -> (Pia.Mem.Heap.close hk; Pia.Mem.Heap.close hv; Pia.Mem.Heap.close hu; Pia.Mem.Heap.close hz; Err e)
  | Ok hb ->
  let m : mutable Pia.Mem.BtreeMap.btree_map u16 u8 (Pia.Mem.Heap.typed u16 r) (Pia.Mem.Heap.typed u8 r) (Pia.Mem.Heap.typed u32 r) (Pia.Mem.Heap.typed usize r) (Pia.Mem.Heap.typed bool r) =
    Pia.Mem.BtreeMap.with_capacity<u16, u8> (Pia.Mem.Heap.of_heap<u16> hk) (Pia.Mem.Heap.of_heap<u8> hv)
      (Pia.Mem.Heap.of_heap<u32> hu) (Pia.Mem.Heap.of_heap<usize> hz) (Pia.Mem.Heap.of_heap<bool> hb) 1? in
  defer Pia.Mem.BtreeMap.free m;
  let _, a = Pia.Mem.BtreeMap.insert m 20 2? in
  let e, b = Pia.Mem.BtreeMap.insert m 10 1? in
  e <- 11;
  assert a && b;
  assert Pia.Mem.BtreeMap.contains m 10 && Pia.Mem.BtreeMap.contains m 20 && Pia.Mem.BtreeMap.contains m 15 = false;
  let d = Pia.Mem.BtreeMap.erase m 10 in
  assert d && Pia.Mem.BtreeMap.contains m 10 = false && Pia.Mem.BtreeMap.contains m 20;
  Ok ()
```

## Text and data formats

| Module | What it gives |
| --- | --- |
| [`Pia.Text.String`](../lib/Pia/Text/String.pia) | `string r`, owned text of 32 bytes: up to 30 inline, or a lease on a buffer of whole cache lines from the owner's allocator, never grown by copying. `copy m w` makes one, `empty_in l` an empty one whose room is the block `l`, `view s` lends its bytes, `append s w` writes `w` after them when it fits in the room left (`room s`), returning `false` and changing nothing otherwise, `get s i` reads a byte, `cut s n` keeps the first `n` bytes and makes the rest room again, `free m s` gives the buffer back, and it meets `Eq` and `Hash` by content and `Release`, so a container gives back what it holds, and [`Keyed`](../lib/Pia/Mem/Keyed.pia) and `Make` by a borrowed `[u8]`, so a map of strings is searched by a slice and copies one in only on a miss ([ADR 0114](adr/0114-owned-strings-and-maps-that-give-back-what-they-hold.md)) |
| [`Pia.Text.Rope`](../lib/Pia/Text/Rope.pia) | `rope a ga r`, text that arrives in pieces, kept in leaves that never move ([ADR 0133](adr/0133-ropes-of-page-sized-leaves.md)): a `Pia.Mem.OwnedVec` of strings, every leaf a block of exactly 2^`shift` bytes from one byte allocator, all full but the last, so byte `i` is in leaf `i >> shift` and `at t i` reads it in constant time. `empty` makes one on the default heaps with the target's leaf size (`Pia.Target.rope_shift`: 16 KiB on arm64 macOS, 4 KiB on x86_64 Linux); `empty_with m g s` takes both allocators by move, once, and leaves of 2^s bytes. `append t w ?` fills the last leaf's room, then new leaves, moving no byte already there; on `Err` the rope is cut back to what it held. `truncate t n` keeps the first `n` bytes and `free t` gives every leaf back and ends both allocators. `find t p from` returns the first `span` (`lo`, `hi`) at or after `from` whose bytes are `p`, across leaf boundaries too, and no earlier one (`found t i p`, opened by `found_is`); `edge t i` is the end of the leaf byte `i` is in, `piece t lo hi` lends bytes `lo .. hi` as one slice when they sit in one leaf (`whole t lo hi`, which `edge` gives), and `copy t lo hi dst` copies any run into a buffer, a leaf at a time. Every contract is stated in the opaque `size t`, `byte t i` and `fine t`, so a client's goals never see a leaf |
| [`Pia.Text.Json.Spec`](../lib/Pia/Text/Json/Spec.pia) | RFC 8259's token grammar, as spec functions over bytes, which the rest of the JSON modules are proved against ([ADR 0045](adr/0045-json-derived-codecs-and-conforming-dom.md)) |
| [`Pia.Text.Json.Lex`](../lib/Pia/Text/Json/Lex.pia) | A JSON tokenizer over a byte slice that never reads outside its input and always ends |
| [`Pia.Text.Json.Write`](../lib/Pia/Text/Json/Write.pia) | A JSON writer into a caller's buffer, whose room is its precondition, so nothing fails at run time |
| [`Pia.Text.Json.Read`](../lib/Pia/Text/Json/Read.pia) | The token readers that derived decoders are built from |
| [`Pia.Text.Json.Derive`](../lib/Pia/Text/Json/Derive.pia) | `@derive(json)`: the metaprograms that write a JSON codec for a type |
| [`Pia.Text.Json.Dom`](../lib/Pia/Text/Json/Dom.pia) | A JSON document as a recursive sum type over spans of its input, copying no text ([ADR 0047](adr/0047-recursive-sum-types-and-shared-references.md)) |
| [`Pia.Text.Json.Shape`](../lib/Pia/Text/Json/Shape.pia) | Checks that a JSON DOM has the shape of a type, and builds that type from it, with `@derive(json_dom)` ([JSON](json.md)) |
| [`Pia.Format.Safetensors`](../lib/Pia/Format/Safetensors.pia) | The safetensors container that model weights come in, read from a file's bytes and proved total and safe on every input ([ADR 0067](adr/0067-release-0-1-0-a-proved-small-llm.md)) |
| [`Pia.Llm.Tokenizer`](../lib/Pia/Llm/Tokenizer.pia) | llama2.c's byte-pair tokenizer, read from its `tokenizer.bin` and proved ([ADR 0067](adr/0067-release-0-1-0-a-proved-small-llm.md)) |
| [`Pia.Llm.Sample`](../lib/Pia/Llm/Sample.pia) | llama2.c's token sampler: xorshift64* PRNG, `argmax`, temperature scaling, multinomial and top-p sampling, proved in bounds and support-preserving ([ADR 0067](adr/0067-release-0-1-0-a-proved-small-llm.md)) |
| [`Pia.Llm.Llama`](../lib/Pia/Llm/Llama.pia) | llama2.c's Llama 2 transformer: safetensors config & weight validation, `zero_cache`, `forward` (RMSNorm, RoPE, GQA, SwiGLU, residual, classifier), and autoregressive `generate`, proved finite and in bounds. With their `gpu` flag the matrix-vector products are `Pia.Float.MatvecGpu`'s, and a GPU that cannot run one is the error `GpuFailed` ([the model on the GPU](llm.md#on-the-gpu), [ADR 0067](adr/0067-release-0-1-0-a-proved-small-llm.md)) |

## Compression and images

The codecs are proved total and safe on every input, and allocate nothing: the caller lends every buffer ([ADR 0054](adr/0054-proved-gif-and-inflate-codecs.md)).

| Module | What it gives |
| --- | --- |
| [`Pia.Image.Bits`](../lib/Pia/Image/Bits.pia) | LSB-first bit readers and writers over a byte slice, as GIF and deflate read them |
| [`Pia.Image.Raster`](../lib/Pia/Image/Raster.pia) | An image's dimensions and the indices of its samples |
| [`Pia.Image.Gif.Spec`](../lib/Pia/Image/Gif/Spec.pia) | What a GIF means, as spec functions: the LZW dictionary of GIF89a |
| [`Pia.Image.Gif.Lzw`](../lib/Pia/Image/Gif/Lzw.pia) | GIF's LZW decoder, proved against the spec's dictionary |
| [`Pia.Image.Gif.Ref`](../lib/Pia/Image/Gif/Ref.pia) | GIF89a's LZW reading of a whole code stream, as a trace spec (`lzw_ok`), which `Lzw`'s decoder is proved against |
| [`Pia.Image.Gif.LzwEncode`](../lib/Pia/Image/Gif/LzwEncode.pia) | GIF's LZW encoder |
| [`Pia.Image.Gif.Decode`](../lib/Pia/Image/Gif/Decode.pia) | The GIF container, proved to accept exactly what the spec's block grammar accepts |
| [`Pia.Image.Gif.Encode`](../lib/Pia/Image/Gif/Encode.pia) | Animated GIF encoding |
| [`Pia.Image.Gif.Quantise`](../lib/Pia/Image/Gif/Quantise.pia) | An RGB raster to a palette of at most 256 colours and an index raster |
| [`Pia.Compress.Huffman`](../lib/Pia/Compress/Huffman.pia) | Canonical Huffman codes as deflate defines them, with the completeness check and decoding |
| [`Pia.Compress.Inflate.Spec`](../lib/Pia/Compress/Inflate/Spec.pia) | The parts of a deflate block, as spec functions |
| [`Pia.Compress.Inflate.Ref`](../lib/Pia/Compress/Inflate/Ref.pia) | What a deflate stream says, as a trace of its blocks (`stream_ok`), of a dynamic block's code lengths (`cl_from`) and of a Huffman block's symbols (`blk_ok`), which `Inflate`'s `inflate_ref` and `codes_ref` are proved against |
| [`Pia.Compress.Inflate`](../lib/Pia/Compress/Inflate.pia) | Deflate decoding into a caller's buffer, after zlib's `puff.c` |
| [`Pia.Compress.Zlib`](../lib/Pia/Compress/Zlib.pia) | The zlib format, with `adler32` proved equal to RFC 1950's definition |

## Hashes and signature checks

Each is proved to compute what its standard defines, for every input, allocates nothing, and is tested on the standard's vectors and beside the proved C that Pia signs with. They check signatures, and nothing here makes one: no function takes a secret, so none is written to take the same time for every input.

| Module | What it gives |
| --- | --- |
| [`Pia.Crypto.Message`](../lib/Pia/Crypto/Message.pia) | What a hash is specified over: the theory `Bytes`, whose strings a proof can name, and the concept `Message`, met by any record with a length and bytes. A program hands a message over as two slices, so a short prefix needs no copy of what follows it; `halves` proves a buffer cut in two is the same message |
| [`Pia.Crypto.Sha256`](../lib/Pia/Crypto/Sha256.pia) | SHA-256 (FIPS 180-4) |
| [`Pia.Crypto.Sha512`](../lib/Pia/Crypto/Sha512.pia) | SHA-512 (FIPS 180-4), over any `Message` |
| [`Pia.Crypto.Keccak`](../lib/Pia/Crypto/Keccak.pia) | SHAKE128 and SHAKE256 (FIPS 202), over any `Message` |
| [`Pia.Crypto.Ed25519.Verify`](../lib/Pia/Crypto/Ed25519/Verify.pia) | `verify`, whether an Ed25519 signature is good, proved to answer as RFC 8032's own program in section 6 does |
| [`Pia.Crypto.Ed25519.Field`](../lib/Pia/Crypto/Ed25519/Field.pia) | The integers modulo 2^255 - 19, as numbers |
| [`Pia.Crypto.Ed25519.Limbs`](../lib/Pia/Crypto/Ed25519/Limbs.pia) | The same in five limbs of 51 bits, which the program computes with |
| [`Pia.Crypto.Ed25519.Scalar`](../lib/Pia/Crypto/Ed25519/Scalar.pia) | 256-bit numbers, and numbers modulo the order of Ed25519's base point |
| [`Pia.Crypto.Ed25519.Curve`](../lib/Pia/Crypto/Ed25519/Curve.pia) | RFC 8032's points of edwards25519, and decoding them |
| [`Pia.Crypto.Ed25519.Group`](../lib/Pia/Crypto/Ed25519/Group.pia) | The theory `Edwards`: the points of edwards25519 are a commutative group. Its model is in Lean, which proves that 2^255 - 19 is prime and that addition is associative |
| [`Pia.Crypto.Ed25519.Law`](../lib/Pia/Crypto/Ed25519/Law.pia) | `Field`'s numbers are the ones `Edwards` is about, and a square root of a quotient without dividing |
| [`Pia.Crypto.Ed25519.Sums`](../lib/Pia/Crypto/Ed25519/Sums.pia) | RFC 8032's sums and multiples of points are the group's |
| [`Pia.Crypto.Ed25519.Combine`](../lib/Pia/Crypto/Ed25519/Combine.pia) | `combine`, two multiples of points in one pass over the bits of both, in signed digits |
| [`Pia.Crypto.MlDsa.Verify`](../lib/Pia/Crypto/MlDsa/Verify.pia) | `verify`, whether an ML-DSA-65 signature is good, proved to answer as FIPS 204's algorithms 3 and 8 do |
| [`Pia.Crypto.MlDsa.Ring`](../lib/Pia/Crypto/MlDsa/Ring.pia) | Polynomials modulo 8380417, and the number-theoretic transform and its inverse |
| [`Pia.Crypto.MlDsa.Sample`](../lib/Pia/Crypto/MlDsa/Sample.pia) | Polynomials drawn from a stream of hashed bytes |
| [`Pia.Crypto.MlDsa.Decode`](../lib/Pia/Crypto/MlDsa/Decode.pia) | What the bytes of a key and a signature say |

## The system and the GPU

| Module | What it gives |
| --- | --- |
| [`Pia.Sys.Posix`](../lib/Pia/Sys/Posix.pia) | The contracts of the POSIX functions Pia calls, as one interface that every target meets ([ADR 0057](adr/0057-posix-module-per-target-behind-one-interface.md)) |
| [`Pia.Sys.Fs`](../lib/Pia/Sys/Fs.pia) | Files and folders over `Pia.Sys.Posix`, written once for both targets: a `@linear` `file` that must be closed exactly once, `open_read`, `create`, `read_some`, `write_all` and `close`; a folder's entries by name, `open_folder`, `next_entry` and `close_folder`; and `make_folder`, `remove_folder`, `remove` and `rename`. Each fails with a decoded `errno` |
| [`Pia.Sys.Parts`](../lib/Pia/Sys/Parts.pia) | One file that several threads or tasks write at once, each its own bytes: `whole` makes a `file` into a `@linear` `part`, which `split` and `join` cut and mend, `places` lends a part's bytes for a `spread` to slice, and `write_at` and `read_at` say where they go. Two writes are proved to be of different bytes ([below](#one-file-several-writers)) |
| [`Pia.Sys.Process`](../lib/Pia/Sys/Process.pia) | Other programs: `start program args env` gives a `@linear` `process`, which must be waited for exactly once, `start_to` sends its output and errors to files, and `wait` says whether it `Exited` with a status or was `Killed` by a signal. There is no shell, and the environment is the one given, such as `main`'s own |
| [`Pia.Sys.Thread`](../lib/Pia/Sys/Thread.pia) | Threads of the operating system, for writing schedulers on: `spawn g n` starts one that runs `g n` and gives a `@linear` handle, `join` waits for it and is what it returned, and `cores` is how many can run at once. What the body captures and what it returns are `Sendable`, and what it borrows stays lent until the `join`. The body may use no module state that belongs to one thread, but it may use what is [`@per_thread`, `@locked` or atomic](tour.md#module-state), so it boxes values and fills containers as any code does. At most 1,022 threads run beside the first. Programs use `spread` or `Pia.Task`. [Every order](#every-order) of a small program's threads can be checked |
| [`Pia.Sys.Bell`](../lib/Pia/Sys/Bell.pia) | A thread sleeps until another wakes it, over a pipe: `ring` counts, so one that comes before the `hear` is not lost. Schedulers wake their workers with it |
| [`Pia.Sys.Helper`](../lib/Pia/Sys/Helper.pia) | A thread that does one job after another for whoever has the other end of its socket: `hire`, `hand_over`, `dismiss`, and `pack` and `unpack` for a job and what it returned. Both `Offload` modules are made of it |
| [`Pia.Sys.Pages`](../lib/Pia/Sys/Pages.pia) | Memory from the system with no `unsafe`: `map s n`, n bytes of zeroed pages (or none) borrowed from the address space `s` and committed as they are touched, `release b`, which lets the system drop whole pages and stop charging them to the process (`MADV_DONTNEED` on Linux, `MADV_FREE_REUSABLE` on macOS, where `MADV_DONTNEED` frees nothing), and `reuse b`, which charges them again before they are used; mmap and madvise are contracted externs ([ADR 0100](adr/0100-freeing-allocators.md), amended) |
| [`Pia.Sys.Net`](../lib/Pia/Sys/Net.pia) | Sockets that never block ([#79](https://github.com/pia-language/pia-lang/issues/79)), on Linux and macOS: `address` over `V4` and `V6` hosts, `listen_at`, `accept_one`, `start_connect`, `pair`, `receive`, `send_some`, `finish` and `close`. Programs use `Pia.Io`, which waits for them |
| [`Pia.Sys.Poll`](../lib/Pia/Sys/Poll.pia) | Which descriptors are ready ([#79](https://github.com/pia-language/pia-lang/issues/79)), over epoll on Linux and kqueue on macOS: `open_poller`, `attach` and `detach`, `changes`, which waits for some, and `now`, a clock that only goes forward. Programs use `Pia.Io` |
| [`Pia.Sys.Gen.arm64_macos`](../lib/Pia/Sys/Gen/arm64_macos.pia) | The bindings for arm64 macOS, generated from the system headers by `tools/bindings/gen.py`, which CI checks are current |
| [`Pia.Sys.Gen.x86_64_linux`](../lib/Pia/Sys/Gen/x86_64_linux.pia) | The same for x86_64 Linux |
| [`Pia.Par`](../lib/Pia/Par.pia) | The collectives a `spread` body calls, each a proved `@collective` function over every iteration's argument: `sum`, `least`, `most`, `any`, `every` and the barrier `exchange`; `sum`'s contract is the exact sum, over the spec fold `sum_upto` ([ADR 0086](adr/0086-spread-collectives.md), [Collectives](tour.md#collectives)) |
| [`Pia.Exec`](../lib/Pia/Exec.pia) | Senders, receivers and fork/join ([ADR 0106](adr/0106-senders-and-receivers.md), steps 1 and 3), C++'s `std::execution` with proofs. `Protocol`: the `Receiver`, `Sender` and `Scheduler` concepts, `completion t e` (`Value`, `Error`, `Stopped`), `connect`, `start_op` and `run`, the senders `just` and `now`, and the `inline` scheduler; a receiver is a `@linear` record its completions take `moved`, so each operation completes it exactly once. `Fork`: the `Monoid` and `Commutative_monoid` concepts, whose laws each instance proves, `fork` (cut points for `k` parts), `bulk` (a `spread` that folds each part), `join` and `reduce`, whose result is proved equal to the sequential `fold_map`, once for every monoid ([Fork and join](#fork-and-join)) |
| [`Pia.Task`](../lib/Pia/Task.pia) | [Functions that wait](tour.md#functions-that-wait), run as tasks ([#78](https://github.com/pia-language/pia-lang/issues/78)): `pause`, where a task stops, the concept `Task t r` that the frame of each such function meets, `run`, which runs a task to its end on the calling thread ([Running a task](#running-a-task)), `run_deterministic`, which has the tasks take turns in an order drawn from a seed, and `spawn` and `join`, which start others beside it and wait for them ([Tasks beside each other](#tasks-beside-each-other)). One thread runs them all: a scheduler over several is [designed](concurrency.md#the-scheduler-is-pia), not built |
| [`Pia.Task.Fibre`](../lib/Pia/Task/Fibre.pia) | Green threads: tasks that each have a stack of their own, so an ordinary function can stop at any depth of calls ([Green threads](#green-threads), [ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)). `run`, `spawn` and `join` as for `Pia.Task`, `rest`, which lets the others run, `await`, which runs a function that waits, and `spawn_deep`, for a body whose stack depends on its arguments |
| [`Pia.Task.Crew`](../lib/Pia/Task/Crew.pia) | Green threads that several OS threads run ([Green threads on several OS threads](#green-threads-on-several-os-threads), ADR 0119, section 7). `run n g` runs a body and all that it spawns on `n` workers, each with a queue of its own that the others take from when they have nothing to do. `spawn`, `join`, `rest` and `spawn_deep` are as for `Pia.Task.Fibre`, with a `hand` for the `fibre`. What a task uses after it stopped must be `Sendable`, since it may go on in another OS thread. `spawn_local` starts a task that stays in one OS thread ([Tasks that stay in one OS thread](#tasks-that-stay)). A module that makes tasks wait uses `wait_at` and `open_door` |
| [`Pia.Task.Crew.Lock`](../lib/Pia/Task/Crew/Lock.pia) | Locks between tasks of a crew. `mutex_of x` makes one that owns its data, `lock k m f` runs `f` on the data once it is this task's turn, and `into_inner` gives the data back. Tasks have their turns in the order they came |
| [`Pia.Task.Crew.Chan`](../lib/Pia/Task/Crew/Chan.pia) | Channels between tasks of a crew, as `Pia.Chan` has them for tasks of one OS thread. `make n` gives the two ends of one with room for `n` values, `send k s x` waits for room and `recv k r` for a value, `clone` makes another sender, and `close` ends one end. `offer` and `poll` are `send` and `recv` that never wait, and `close_with` gives a function what was sent and not received, for values that cannot be dropped. When `ready r` says that a value is there, `next k r` takes it, without waiting and with no error to handle: nobody but the receiver can take it, which the state `flow r.id` says ([a state that threads share](theories.md#a-state-that-threads-share)) |
| [`Pia.Task.Crew.Scope`](../lib/Pia/Task/Crew/Scope.pia) | Any number of tasks of a crew behind one handle ([Many tasks and what they tell each other](#many-tasks-of-a-crew)). `make`, or `make_bounded n` for at most `n` at a time, `start k s body`, which waits for room, and `close k s`, which waits until all have ended |
| [`Pia.Task.Crew.Signal`](../lib/Pia/Task/Crew/Signal.pia) | What tasks of a crew tell each other without a value: an `event` (`set`, `clear`, `until`), a `semaphore` (`acquire` gives a permit that has to be released) and a `barrier` (`arrive`) |
| [`Pia.Task.Crew.Promise`](../lib/Pia/Task/Crew/Promise.pia) | A value that one task of a crew gives and others wait for: `make_promise` gives a promise, which has to be kept with `keep`, and a future, for `take` or `read`. A `once` is set at most once, by `offer` or by the first task that calls `read_or` |
| [`Pia.Task.Crew.Io`](../lib/Pia/Task/Crew/Io.pia) | Sockets and time for tasks of a crew ([Sockets and time for a crew](#sockets-and-time-for-a-crew)), as `Pia.Io` has them for tasks of one OS thread. `listen`, `accept`, `connect`, `read`, `write_all`, `sleep`, `limit_to`, `stop`, each given the hand |
| [`Pia.Tls`](../lib/Pia/Tls.pia) | TLS 1.3 for tasks of a crew, over BoringSSL ([TLS for a crew](#pia-tls), [ADR 0151](adr/0151-tls-through-boringssl.md)): `accept` and `connect` shake hands over a `Pia.Task.Crew.Io.stream`, in a time you give, then `receive`, `send`, `end_writes` and `hang_up`; `chosen` is what ALPN settled, and `why` BoringSSL's number for a failure |
| [`Pia.Tls.Session`](../lib/Pia/Tls/Session.pia) | One side of a TLS connection in memory, which never waits: `for_server` and `for_client` make a `config`, `serve` and `call` a session, `greet` goes on with the handshake, `open_some` and `seal_some` are the program's side, and `feed` and `drain` the socket's |
| [`Pia.Tls.Boring`](../lib/Pia/Tls/Boring.pia) | The 38 functions of BoringSSL that these call, each with a trusted contract |
| [`Pia.Task.Crew.Offload`](../lib/Pia/Task/Crew/Offload.pia) | Threads for what blocks ([Work that blocks a crew](#work-that-blocks-a-crew)), as `Pia.Io.Offload` has them for tasks of one OS thread: `open_pool`, `offload` and `close_pool` |
| [`Pia.Task.Crew.Frames`](../lib/Pia/Task/Crew/Frames.pia) | Functions that wait, as tasks of a crew ([Functions that wait, as tasks of a crew](#functions-that-wait-in-a-crew)): `run n (g a)`, `spawn (g a)`, `wait (join h)`, `wait (in_place f)`, and `join_from` and `in_place_from` for a green thread |
| [`Pia.Task.Crew.Frames.Chan`](../lib/Pia/Task/Crew/Frames/Chan.pia) | The channels of `Pia.Task.Crew.Chan` for such tasks: `wait (send tx x)`, `wait (recv rx)` and `close` |
| [`Pia.Task.Crew.Frames.Lock`](../lib/Pia/Task/Crew/Frames/Lock.pia) | The locks of `Pia.Task.Crew.Lock` for such tasks: `wait (lock m f)` |
| [`Pia.Task.Crew.Frames.Io`](../lib/Pia/Task/Crew/Frames/Io.pia) | The sockets and the time of `Pia.Task.Crew.Io` for such tasks: `wait (accept l)`, `wait (connect to' ns)`, `wait (read s buf)`, `wait (write_all s buf)`, `wait (sleep ns)`, `limit_to`, `stop` |
| [`Pia.Task.Crew.Frames.Signal`](../lib/Pia/Task/Crew/Frames/Signal.pia) | The events, semaphores and barriers of `Pia.Task.Crew.Signal` for such tasks: `set`, `wait (until e)`, `wait (acquire s)`, `wait (release p)`, `wait (arrive b)` |
| [`Pia.Task.Crew.Frames.Promise`](../lib/Pia/Task/Crew/Frames/Promise.pia) | The promises of `Pia.Task.Crew.Promise` for such tasks: `keep`, `wait (take f)`, `wait (read f g)` and `offer` |
| [`Pia.Task.Crew.Frames.Scope`](../lib/Pia/Task/Crew/Frames/Scope.pia) | Any number of such tasks behind one handle: `make`, `make_bounded n` for at most `n` at a time, `make_in n m`, whose tasks take their memory from the allocator `m`, `wait (start s (g a))`, which waits for room, and `wait (close s)`, which waits until all have ended and gives `m` back |
| [`Pia.Task.Crew.Net`](../lib/Pia/Task/Crew/Net.pia) | What the two above ask the system for: each worker's poller and its timers, and the gate at a socket where tasks wait |
| [`Pia.Task.Crew.Line`](../lib/Pia/Task/Crew/Line.pia) | For writing more of these: tasks that wait for the same thing, first in, first out, each in a place on its own stack |
| [`Pia.Task.Queue`](../lib/Pia/Task/Queue.pia) | The queue under `Pia.Task`: the tasks that can go on, first in, first out, linked through their own cells, so waking one takes no memory. A `line` is what tasks wait in, and a task that would end while one still names it stops the program. Programs use `Pia.Task` |
| [`Pia.Task.Scope`](../lib/Pia/Task/Scope.pia) | As many tasks as a program starts, behind one handle: `make`, or `make_in m` to take their memory from the allocator `m`, `start`, which starts a task in a scope, and `close`, which waits until all have ended and gives `m` back ([Any number of tasks](#any-number-of-tasks)) |
| [`Pia.Task.Deque`](../lib/Pia/Task/Deque.pia) | A worker's queue of tasks, for schedulers over several threads, on a buffer of 288 atomic words: `push`, which only its owner calls, `take`, which any thread may, and `steal`, which moves the front half to another deque. Every index is proved, and so is that each call ends, whatever other threads do. That each task is taken once, in the order that they were put, is proved for any number of threads in [`Deque.lean`](../tests/lean/Deque.lean), from the [steps of the compiled code](#writing-a-lock). The workers of `Pia.Task.Crew` use it |
| [`Pia.Task.Board`](../lib/Pia/Task/Board.pia) | Where a `spread` says that it has parts left to run, on a buffer of 128 atomic words: `put_up`, `come_in`, which any worker with nothing else to do may call, `shut` and `leave`, which says who was the last |
| [`Pia.Task.Spread`](../lib/Pia/Task/Spread.pia) | What a `spread` runs on ([What runs a spread](#pia-task-spread)). Programs do not call it: piac makes the call of each loop |
| [`Pia.Task.Idle`](../lib/Pia/Task/Idle.pia) | Which workers of a scheduler sleep, on a buffer of atomic words, so that a new task wakes one of them and not all. `rest` puts a worker on the list, `rouse` gives the one to wake, or none while a worker hunts for tasks, and `hunt` and `found` start and end that. That no task waits while every worker sleeps is proved for any number of workers, given that threads agree on the order of their steps, which is proved for small cases under RC11 and both targets' memory models ([idle](../tests/memory/idle.pia)) |
| [`Pia.Task.Finish`](../lib/Pia/Task/Finish.pia) | One task waits for the end of another on any thread, in one word of the task that ends: `await`, `finish`, which gives the task that waits, and `over`. Of the two that come, the second always sees the first |
| [`Pia.Task.Shared`](../lib/Pia/Task/Shared.pia) | The queue that all workers share, first in, first out and of any length: `put`, which any thread may call and which never waits, `take` and `some`. The tasks are linked, so it takes no memory. Trusted, since it follows their addresses |
| [`Pia.Task.Inbox`](../lib/Pia/Task/Inbox.pia) | The tasks that other threads have for one worker, which alone may run them: `post`, which says whether the worker sleeps and has to be woken, `empty_out`, and `doze`, which refuses a worker that has a task there. Trusted, since it follows the tasks' addresses |
| [`Pia.Task.Turns`](../lib/Pia/Task/Turns.pia) | Whose turn it is on a worker of `Pia.Task.Crew`, with the proofs that every task has one ([Every task has its turn](#every-turn)) and that a unit that is given back wakes one task, which finds it. Nothing in it is trusted |
| [`Pia.Task.Nook`](../lib/Pia/Task/Nook.pia) | Data that the tasks of one thread share, for writing what they wait for on ([#81](https://github.com/pia-language/pia-lang/issues/81)): `take` gives the data and a `@linear` right to `put` it back, `start_read` lends it where it is to any number that only read, `share` makes another hold on it, and `leave` gives the data to the last one that goes. Channels, signals and promises are built on it, with nothing trusted in them |
| [`Pia.Task.Ring`](../lib/Pia/Task/Ring.pia) | Room for a fixed number of values, first in, first out: `room`, `add_last`, `take_first` and `free`. Values are moved in and out, never copied |
| [`Pia.Task.Cancel`](../lib/Pia/Task/Cancel.pia) | A token that asks tasks to stop: `make`, `cancel`, `is_cancelled`, `check`, which fails with `Cancelled`, and `pause_or`, which pauses first ([Cancelling a task](#cancelling-a-task)) |
| [`Pia.Chan`](../lib/Pia/Chan.pia) | Channels between tasks ([#80](https://github.com/pia-language/pia-lang/issues/80)): `make`, `send`, which moves a value in and waits for room, `recv`, `select`, which receives from whichever of two has a value, `clone` for another sender, and `close` for each end. The tasks of one thread share it; what a second thread runs may not reach it ([Channels between tasks](#channels-between-tasks)) |
| [`Pia.Sync`](../lib/Pia/Sync.pia) | Locks between tasks ([#80](https://github.com/pia-language/pia-lang/issues/80)) that own their data: `mutex_of`, `lock` and `lock2`, `rwlock_of`, `read` and `write`, and `into_inner`, which ends one ([Locks that own their data](#locks-that-own-their-data)) |
| [`Pia.Sync.Handover`](../lib/Pia/Sync/Handover.pia) | Data that one thread hands to the next, for writing locks on ([#81](https://github.com/pia-language/pia-lang/issues/81)): a `slot` gives it to who asks first, a `desk` in the order of the numbers that threads draw, and a `board` in that order too, to many readers at once ([Writing a lock](#writing-a-lock)) |
| [`Pia.Sync.Spin`](../lib/Pia/Sync/Spin.pia) | Locks between threads, for a few steps at a time ([#80](https://github.com/pia-language/pia-lang/issues/80)): `spin_of<@level(n)> x`, `lock`, `lock2` and `into_inner`. They are taken in rising order of level, which piac checks ([Locks between threads](#locks-between-threads)) |
| [`Pia.Sync.Signal`](../lib/Pia/Sync/Signal.pia) | What else tasks wait for: an `event` that `set` says has happened and `until` waits for, a `semaphore` whose permits `acquire` and `release` hand round, and a `barrier` that `arrive` waits at until all have come. All three are for the tasks of one thread ([Events, permits and barriers](#events-permits-and-barriers)) |
| [`Pia.Sync.Promise`](../lib/Pia/Sync/Promise.pia) | A value to come: a `promise`, which one task has to `keep`, and its `future`, which others `read` or one may `take`; and `once`, a value that is set at most once ([Promises](#promises)) |
| [`Pia.Io`](../lib/Pia/Io.pia) | Tasks that wait for the world outside ([#79](https://github.com/pia-language/pia-lang/issues/79)): `open_io` gives a thread its loop, `sleep` stops a task for a while, `listen`, `accept`, `connect`, `read` and `write_all` talk to other programs, `limit_to` and `stop` end a wait, a `group` ends many, and `close_io` ends the loop ([Tasks that sleep](#tasks-that-sleep), [Streams](#streams), [Stopping many waits at once](#stopping-many-waits-at-once)) |
| [`Pia.Io.Console`](../lib/Pia/Io/Console.pia) | Text to the screen: `print` writes to standard output and `print_error` to standard error ([Text to the screen](#text-to-the-screen)) |
| [`Pia.Io.Timers`](../lib/Pia/Io/Timers.pia) | What is due when, the earliest first: a binary heap over a slice, whose order is proved. `Pia.Io` keeps its sleepers in one |
| [`Pia.Io.Offload`](../lib/Pia/Io/Offload.pia) | Threads for what blocks: `open_pool` makes a pool with a limit, `offload` runs a function on one of its threads while only the task that asked waits, and `close_pool` ends them ([Work that blocks](#work-that-blocks)) |
| [`Pia.Io.Files`](../lib/Pia/Io/Files.pia) | Files for tasks: `write_part` and `read_part` take a `part` of a file, do the work on a pool's thread while the other tasks go on, and give the part back ([Files in tasks](#files-in-tasks)) |
| [`Pia.Gpu`](../lib/Pia/Gpu.pia) | Devices, buffers and kernels on the GPU through a Metal host shim, which `--trust-report` lists as trusted ([ADR 0068](adr/0068-gpu-compute-through-spirv-and-metal.md)) |

A spread marked `@place(gpu)` runs on the GPU without calling `Pia.Gpu` itself: [the GPU demo](placed.pia.md) shows one.

### One file, several writers

A `file` of `Pia.Sys.Fs` has one owner, who writes it from start to end. `whole` turns it into a `part`: a range of the file's bytes that its owner alone writes, at first all of them. `split` cuts a part in two and `join` puts two neighbours back together, so two tasks can each own a part, and `file_of` gives back the file to close.

A `spread` needs no split. `places p` lends one `place` for each byte of a part. A place takes no memory: it only says, in proofs, which byte of which file it stands for. An iteration that writes a tile of the file takes the slice of places for that tile, and `write_at` requires the slice to match the offset it writes at. So the goals that prove two slices of a buffer apart prove two writes to a file apart.

```console
$ piac --emit=interface -o . lib/Pia/Sys/Gen/arm64_macos.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Fs.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Parts.pia
```

<!-- example: tiles.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Sys.Parts.FileParts { part, place, from, places, write_at }

(* Writes n tiles of 256 bytes at once, and says which of them were written. *)
let write_tiles (p : borrowed inout mutable part) (img : [u8]) (n : usize) (ok : borrowed inout mutable [bool]) : unit
  requires n <= 1000 && len img = n * 256 && p.at = 0 && p.size = n * 256 && len ok = n
  ensures p.fd = (old p).fd && p.at = (old p).at && p.size = (old p).size
= let fd = p.fd in
  let ps : mutable [place] = places p in
  spread i in 0 .. n do
    ok.[i] <- (match write_at fd ps.[i * 256 .. i * 256 + 256] (i * 256) img.[i * 256 .. i * 256 + 256] with
      | Ok -> true
      | Err _ -> false)
  done
```

An iteration that takes one byte of the next tile fails its proof, as [parts_races](../tests/std/parts_races.pia) shows. The proofs are about writes made through `Pia.Sys.Parts`: another program, a second `open` of the same path, or a `file` built by hand from a descriptor number can still write the same bytes.

### Running a task

A function that waits, given to `Pia.Task.run`, is a task. `run` takes the frame, resumes it until it has ended, and returns what it returned. Its contract is the function's own: whatever `ensures` promises of the result holds of `run`'s.

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Cache.pia
```

```console
$ piac --emit=interface -o . lib/Pia/Task/Queue.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task.pia
```

<!-- example: running.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks { pause, run }

let two_more (n : int{0..999}) : u32 @suspends
  ensures result = n + 2
= wait pause;
  let m : u32 = n + 1 in
  wait pause;
  m + 1

let four_more (n : int{0..99}) : u32
  ensures result = n + 4
= wait (two_more (wait (two_more n)))

let main () : i32
  ensures result = 0
= if run (four_more 3) = 7 then 0 else 1
```

A `main` that waits needs no `run`: with `Pia.Task` imported, `let main () : i32 @suspends` is run as the first task, and the program ends when it does.

`run` is written over the concept `Task`, whose members are what a program that runs tasks itself calls: `resume` runs a task to its next stop, `is_done` says whether it has ended, and `outcome` takes the task and gives what it returned. `left`, how many more times it stops, falls at each step, so a loop that runs a task to its end is proved to end. With optimisation on, `run (four_more n)` compiles to `n + 4`.

### Tasks beside each other

`spawn` starts a task that runs beside the one that spawned it, and `join` waits for it to end and is what it returned:

<!-- example: spawning.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks { pause, run, spawn, join }

let largest (xs : borrowed [u32]) : u32 @suspends
  ensures forall (k in 0 .. len xs). xs.[k] <= result
= let m : mutable u32 = 0 in
  for i in 0 .. len xs
    invariant forall (k in 0 .. i). xs.[k] <= m
  do
    (if m < xs.[i] then m <- xs.[i]);
    if i % 64 = 0 then wait pause
  done;
  m

let largest_of_two (xs : borrowed [u32]) (ys : borrowed [u32]) : u32 @suspends
  ensures forall (k in 0 .. len xs). xs.[k] <= result
  ensures forall (k in 0 .. len ys). ys.[k] <= result
= match spawn (largest xs) with
  | Ok other ->
    let y = wait (largest ys) in
    let x = wait (join other) in
    if x < y then y else x
  | Err first ->
    let x = run first in
    let y = wait (largest ys) in
    if x < y then y else x
```

- **What a task returns is what its function promised.** `join`'s contract is the spawned function's own `ensures`, about the arguments it was given, so the caller proves with it as if it had called the function.
- **A task may borrow.** `spawn (largest xs)` lends `xs` to the task for as long as its handle, `other`, lives. Writing to `xs` before the `join` is an error, by name, in a call, through another view of it or in a `spread`, and so is returning the handle past the end of `xs`. A task may also write a slice it is lent as `inout mutable`: see [below](#tasks-that-write-one-buffer). Any other `inout` parameter is refused.
- **A task may own.** A `moved` parameter goes into the task with the call that makes it, and the function's body answers for it as in any call: a `@linear` value is consumed on every path, and one with a `drop` is dropped where its owner ends. The task is `@linear`, so it cannot be left unfinished and lose what it holds. What a task returns may be owned too, and belongs to who joins it. So one task can hand another a handle to join: `ended (h : moved task (largest'frame) u32)`.
- **What it borrows stays put and stays the same.** Two things cannot be lent. An array that the spawning function holds itself is in that function's frame, which may move while the function waits: borrow one from the caller, or keep it on the heap. And [module state](tour.md#module-state) may be changed by any task while this one is stopped, so no function that waits may borrow it, spawned or not: give it a copy, or have it read the state itself after each `wait`.
- **It takes what may cross to another task.** The task's frame and its result are `Sendable`, which their fields decide ([concurrency](concurrency.md#types-sendable-and-shareable)). A handle of a `@trusted` module that is not marked `@sendable` stays where it was made; `run` still takes it.
- **Your own handles can say so too.** A task's type is marked `@concurrent`, as `Pia.Task.task` is: code that holds what a value of the type borrows runs beside its owner, so writing any of it while the value lives is an error. A type that holds such a value has the same rule without the mark.
- **Every task is joined, once.** The handle is `@linear`, so piac refuses a path that drops it or joins it twice. When `run` returns, no task is left over.
- **Spawning can fail.** The task's memory is the default heap's, and when there is none `spawn` gives the task back, `Err first`, to run in place. `run` and `wait` never allocate.

One thread runs every task, the one that `run` was given and those spawned from it. A task runs until it stops, then the one that has waited longest runs, so the order is the same each time. `run_deterministic seed f` runs `f` with the tasks taking turns in an order drawn from `seed` instead. The same seed gives the same order, so a test can try many orders, and one that fails for a seed fails for it each time. Tasks that wait for each other, where none can go on, end the program with an abort.

### Any number of tasks

`spawn` gives a handle for each task. A `Pia.Task.Scope.scope` is one handle for as many as a program starts, so a loop can start them:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Scope.pia
```

<!-- example: scopes.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks { run, pause }
import Pia.Task.Scope.Scopes { scope, make, start, close }

let look_at (xs : [u32]) (i : u32) : unit @suspends
= wait pause

let look_at_all (xs : [u32]) (n : u32) : unit @suspends
= match make with
  | Err _ -> ()
  | Ok fresh ->
    let s : mutable scope = fresh in
    for i in 0 .. n do
      match start s (look_at xs i) with
      | Ok -> ()
      | Err f -> run f
    done;
    wait (close s)
```

- **No task outlives its scope.** A scope is `@linear`, so a path that forgets to close it is an error, and `close` waits until every task in it has ended.
- **What the tasks borrow stays lent until then.** `xs` cannot be written between the first `start` and the `close`. As with `spawn`, a task cannot lend an array of its own, which lies in a frame that may move.
- **A task in a scope returns nothing.** What it has to say goes through a [channel](#channels-between-tasks), a [promise](#promises) or a [lock](#locks-that-own-their-data). Use `spawn` and `join` for a task whose result, and what its contract says of it, you need.
- **Memory follows the tasks that are alive.** Each gives its memory back when it ends, not when the scope closes, so a server can run one task for each request in a single scope. With no memory for one more, `start` gives it back, and `run` runs it at once.

The tasks' memory comes from the default heap. `make_in m` makes a scope whose tasks take theirs from `m`, any allocator that frees ([`Pia.Mem.Pool.Freeing`](#memory)), and `close` gives `m` back with all of it returned. A small heap then also says how many tasks there can be at a time:

<!-- example: scope_in.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Mem.Heap.Heaps
import Pia.Task.Tasks { run, pause }
import Pia.Task.Scope.Scopes { scope_in, make_in, start, close }

let turns (k : u32) : unit @suspends
= for i in 0 .. k do wait pause done

let run_in (heap : moved Pia.Mem.Heap.typed u64) (n : u32) : unit @suspends
  requires ready heap
= match make_in heap with
  | Err back -> Pia.Mem.Heap.close back
  | Ok fresh ->
    let s : mutable scope_in (Pia.Mem.Heap.typed u64) = fresh in
    for i in 0 .. n do
      match start s (turns i) with
      | Ok -> ()
      | Err f -> run f
    done;
    let back = wait (close s) in
    Pia.Mem.Heap.close back
```

For now piac takes what `close` gives back to hold what the tasks were lent as well, so a function that closes `m` itself and lends its tasks a slice takes that slice as `borrowed mutable`, also when they only read it ([#2218](https://github.com/pia-language/pia-lang/issues/2218)).

### Tasks that write one buffer

A task may write a slice of a buffer that its caller lent, while other tasks write other slices of it. `piac` proves that no two of them can reach the same cell:

<!-- example: tiles.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks { run, pause }
import Pia.Task.Scope.Scopes { scope, make, start, close }

let fill (xs : inout mutable [u8]) (k : u8) : unit @suspends
= for i in 0 .. len xs do
    xs.[i] <- k;
    if i % 64 = 0 then wait pause
  done

let fill_tiles (xs : borrowed inout mutable [u8]) (n : int{0..1000}) : unit @suspends
  requires len xs = 256 * n + 1
= match make with
  | Err _ -> ()
  | Ok fresh ->
    let s : mutable scope = fresh in
    for i in 0 .. n do
      match start s (fill xs.[256 * i .. 256 * i + 256] 1) with
      | Ok -> ()
      | Err f -> run f
    done;
    xs.[256 * n] <- 2;
    wait (close s)
```

- **Each tile is its task's until the scope closes.** The last cell is in no tile, so writing it beside the tasks is proved. With tiles of 257 cells the proof fails, and gives an `n` and a length for which two tasks meet.
- **What a task may only read, others may read too.** Only a pair of which one writes is asked about. So tasks can share an input, and each write a part of the output.
- **`join` says what was written.** The `ensures` of `fill` about its slice is known once the task has been joined. Before that, reading the slice is an error, because the task may not have written it yet. After a `close` nothing is known of the cells, since a scope does not keep what its tasks promised.
- **The proof looks at the ends of the slices.** It has to see them in the loop's variable and in values from before the loop, as `256 * i` is. An end that is carried from one turn to the next in a mutable variable is refused, and so is a view that an `if` chose.

### Tasks that sleep

A task that waits for something outside the program needs someone to ask the system for it. That is a loop, which a program opens and closes, so one that never waits pays nothing for it:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Fs.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Poll.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Net.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Io/Timers.pia
```

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Io.pia
```

<!-- example: sleeping.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Io.Ios { io, trouble, open_io, close_io, sleep }
import Pia.Task.Tasks { run, spawn, join }

(* The answer, a tenth of a second from now. *)
let slowly (l : borrowed io) (n : int{0..999}) : result u32 trouble @suspends
  ensures (match result with | Ok r -> r = 2 * n | Err _ -> true)
= match wait (sleep l 100'000'000) with
  | Err e -> Err e
  | Ok -> Ok (2 * n)

(* Both, in a tenth of a second and not two. *)
let both (l : borrowed io) : result u32 trouble @suspends
= match spawn (slowly l 1) with
  | Err f -> run f
  | Ok h ->
    let b = wait (slowly l 20) in
    let a = wait (join h) in
    match a with
    | Err e -> Err e
    | Ok x -> (match b with | Err e -> Err e | Ok y -> Ok (x + y))

let main () : i32
= match open_io with
  | Err _ -> 1
  | Ok l ->
    let r = run (both l) in
    close_io l;
    match r with | Ok n -> (if n = 42 then 0 else 2) | Err _ -> 3
```

- **The thread waits once for all of them.** While any task can go on, the loop asks for news now and then without waiting. When none can, the thread sleeps in `epoll_wait` or `kevent` until the first timer is due.
- **A sleep is never short.** `sleep l ns` returns after at least `ns` nanoseconds, by a clock that only goes forward. It may be longer, since other tasks have to stop first, and by up to a millisecond, which is as finely as the system waits here.
- **The loop outlives its sleepers.** `io` is `@linear`, so no path forgets to close it, and what `spawn` starts borrows it until `join`, so it cannot be closed too soon.
- **A thread has one loop.** A second `open_io` fails with `Busy`. A task may share its `io` with others, and each uses the loop of the thread it runs on.
- **Tasks that wait for each other are still found.** When no task can go on and none sleeps, the program stops with the same message as without a loop.

### Streams

A connection to another program is a `stream`. Reading from one and writing to one read like calls that block, and stop only the task that makes them:

<!-- example: talking.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Io.Ios { io, trouble, stream, listener, open_io, close_io, listen, address_of, accept, connect, read, write_all }
import Pia.Mem.Heap.Heaps { global, share, take, give }
import Pia.Sys.Net.Net { host, address }
import Pia.Task.Tasks { run, spawn, join }

(* Sends back the first bytes that come. *)
let answer (c : borrowed stream) : result unit trouble @suspends
= match share<u8> with
  | Err _ -> Err No_memory
  | Ok h ->
    let g : mutable global u8 = h in
    let r : result unit trouble = (match take g 64 with
      | Err _ -> Err No_memory
      | Ok b ->
        let room : mutable = b in
        let r : result unit trouble = (match wait (read c room.slot) with
          | Err e -> Err e
          | Ok n -> wait (write_all c room.slot.[0 .. n])) in
        give g room;
        r) in
    Pia.Mem.Heap.close g;
    r

(* Calls, and says something. *)
let greet (l : borrowed io) (at : address) (words : [u8]) : result unit trouble @suspends
= match wait (connect l at) with
  | Err e -> Err e
  | Ok c ->
    let r : result unit trouble = wait (write_all c words) in
    Pia.Io.close c;
    r

(* Takes one call, which a task beside it makes. *)
let serve (l : borrowed io) (k : borrowed listener) (at : address) (words : [u8]) : bool @suspends
= match spawn (greet l at words) with
  | Err f -> (match run f with | Ok -> false | Err _ -> false)
  | Ok caller ->
    let heard : bool = (match wait (accept l k) with
      | Err _ -> false
      | Ok c ->
        let r : result unit trouble = wait (answer c) in
        Pia.Io.close c;
        match r with | Ok -> true | Err _ -> false) in
    match wait (join caller) with
    | Ok -> heard
    | Err _ -> false

let main () : i32
= match open_io with
  | Err _ -> 1
  | Ok l ->
    let hello : [u8; 5] = [104; 101; 108; 108; 111] in
    let ok : bool = (match listen l { host = V4 0x7F00'0001; port = 0 } 128 with
      | Err _ -> false
      | Ok k ->
        let ok : bool = (match address_of k with
          | Err _ -> false
          | Ok at -> run (serve l k at hello)) in
        Pia.Io.close k;
        ok) in
    close_io l;
    if ok then 0 else 2
```

- **Listening.** `listen l { host = V4 0x7F00'0001; port = 0 } 128` takes calls on this machine only. With port 0 the system picks a port, and `address_of` says which.
- **A buffer comes from the heap, or from the caller.** A task's frame may move while it is stopped, so a slice of its own array cannot cross a `wait`.
- **`read` says when the other side is done.** It gives how many bytes came, at least one, or 0 once the other side has called `finish` or closed. It needs a buffer with room, which the caller proves, so 0 means only that.
- **`write_all` writes everything.** When the system has no room for more, the task stops until it has. A write to a stream whose other end has gone fails with `System`, and never ends the program with a signal.
- **A stream is closed once.** It is `@linear`, so no path forgets to close it or closes it twice, it cannot be closed while a task still uses it, and the loop cannot be closed before its streams.
- **Waiting can have a limit.** After `limit_to s ns`, a read or write that would still wait `ns` from then fails with `Timed_out`, and what has come by then is still read. Calling it again moves the limit, which is how a server gives each request its time, and `no_limit s` takes it away. A `listener` has the same three, and `connect_within l at ns` is `connect` with a limit.
- **Another task can end the wait.** `stop s` makes every read and write of `s` that waits, or would wait later, fail with `Stopped`.
- **Several tasks may share one.** One can read it while another writes. Two that read at once each get some of the bytes, and which is up to chance.

[The test](../tests/std/Inputs/io_stream_run.pia) runs a server with ten clients at once, each of which sends a megabyte and checks what comes back.

### Stopping many waits at once

A server that shuts down has tasks waiting for connections, for requests and for time to pass. Put what they wait for in a `group`, and one `stop` ends every wait:

<!-- example: stopping.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Io.Ios { io, trouble, listener, group, open_io, close_io, listen, accept, sleep, sleep_among, gather, enter, stop }
import Pia.Sys.Net.Net { host }
import Pia.Task.Tasks { run, spawn, join }

(* Whether the wait for a call was ended by `stop`. *)
let hang_on (l : borrowed io) (k : borrowed listener) : bool @suspends
= match wait (accept l k) with
  | Ok c -> Pia.Io.close c; false
  | Err e -> (match e with | Stopped -> true | _ -> false)

(* Does something every hour, until the group stops. *)
let hourly (g : borrowed group) : bool @suspends
= match wait (sleep_among g 3'600'000'000'000) with
  | Ok -> false
  | Err e -> (match e with | Stopped -> true | _ -> false)

let shut_down (l : borrowed io) (g : borrowed group) (k : borrowed listener) : bool @suspends
= enter g k;
  match spawn (hang_on l k) with
  | Err f -> run f
  | Ok calls ->
    match spawn (hourly g) with
    | Err f -> (stop g; let a = run f in let b = wait (join calls) in a && b)
    | Ok chores ->
      let slept : bool = (match wait (sleep l 1'000'000) with | Ok -> true | Err _ -> false) in
      stop g;
      let a = wait (join calls) in
      let b = wait (join chores) in
      slept && a && b

let main () : i32
= match open_io with
  | Err _ -> 1
  | Ok l ->
    let ok : bool = (match listen l { host = V4 0x7F00'0001; port = 0 } 128 with
      | Err _ -> false
      | Ok k ->
        let ok : bool = (match gather l with
          | Err _ -> false
          | Ok g ->
            let ok = run (shut_down l g k) in
            Pia.Io.close g;
            ok) in
        Pia.Io.close k;
        ok) in
    close_io l;
    if ok then 0 else 2
```

- **A stream or a listener enters a group**, with `enter g s`, right after it is made. It is in one group at a time, leaves it when it is closed, and may outlive it.
- **What comes later is stopped too.** After `stop g`, whatever enters `g` is stopped at once, so a connection that was accepted just before is not missed. `stopped g` tells a task that waits for nothing.
- **Sleeping and connecting have forms that take the group**: `sleep_among g ns` and `connect_among l g at ns`, which fail with `Stopped` when the group does.
- **Each task ends by itself.** Its wait fails, and it closes what it owns on the way out, as after any other failure. No task is ended from outside.

### Work that blocks

Some calls keep their thread waiting whatever the program does: a flush to a disk, or a wait for another program. A function that `wait`s may not make one, because every task on its thread would stop ([`@blocking`](codegen.md)). `Pia.Io.Offload` runs it on another thread, and only the task that asked waits:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Nook.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sync/Signal.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Thread.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Helper.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Io/Offload.pia
```

<!-- example: flushing.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Io.Ios { open_io, close_io }
import Pia.Io.Offload.Offloads { pool, open_pool, offload, close_pool }
import Pia.Task.Tasks { run }

let fsync (fd : i32) : i32 @threadsafe @blocking
  ensures true
= extern "fsync"

(* Whether what was written to `fd` is on the disk. *)
let flushed (p : borrowed pool) (fd : i32) : bool @suspends
= match wait (offload p (let [fd] (n : u32) : bool => fsync fd = 0)) with
  | Ok ok -> ok
  | Err _ -> false

let flush (fd : i32) : bool
= match open_io with
  | Err _ -> false
  | Ok l ->
    match open_pool l 4 with
    | Err _ -> (close_io l; false)
    | Ok p -> let r = run (flushed p fd) in close_pool p; close_io l; r
```

- **A pool has a limit.** `open_pool l 4` has at most four threads. Each starts when a job needs it and stays for the next, and a job that finds them all busy waits for its turn.
- **A job is a lambda that takes a `u32`**, which it may ignore. It may borrow what its caller holds, since the caller waits until it is done. What it captures and what it returns must be [`Sendable`](concurrency.md#types-sendable-and-shareable), and it may use module state only if each thread has its own (`@per_thread`), as the default heaps are, or it is `@locked`.
- **`offload` fails with `trouble`** when there is no memory for the job or no thread could be started. The job has then not run.
- **The pool ends last.** It is `@linear` and each job borrows it, so `close_pool` comes after every job, and it ends the threads.

[The test](../tests/std/Inputs/io_offload_run.pia) runs jobs of 50 ms side by side while another task goes on every millisecond.

### Text to the screen

`print` writes bytes to standard output, all of them or an error, and adds nothing, so a line ends where the text says `\n`. This is a whole program:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Io/Console.pia
```

<!-- example: hello.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Io.Console.Console { print }

let main () = print "Hello, world!\n"
```

A write can fail, as on a full disk, so `print` returns a `result`, and `?` after a call passes the error on. `main` may return it ([the program's main](tour.md#the-programs-main)): the program above exits with 1 when it could not say hello, after `pia: main failed: NoSpace` on standard error. `print_error` writes to standard error:

<!-- example: usage.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Io.Console.Console { print, print_error }

let main (args : [[u8]]) =
  if len args = 2 then (print args.[1]?; print "\n")
  else print_error "usage: say <text>\n"
```

Nothing is buffered: each call is one write, so a program that writes much makes its text first. With Bazel, a program that prints lists `//lib/Pia/Io:console` in its `deps`; `coal` finds it by itself.

### Files in tasks

A file is always ready as far as the system says, and then a read of it keeps the thread until the disk answers. `Pia.Io.Files` reads and writes on the threads of a pool, so only the task that asked waits:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Io/Files.pia
```

<!-- example: two_halves.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Io.Files.FileTasks { write_part }
import Pia.Io.Offload.Offloads { pool }
import Pia.Sys.Parts.FileParts { part, split, join }
import Pia.Task.Tasks as T

let save (p : borrowed pool) (m : moved part) (buf : [u8]) : (part, bool) @suspends
  requires len buf <= m.size
  ensures result.0.fd = m.fd && result.0.at = m.at && result.0.size = m.size
= let (back, sent) = wait (write_part p m buf) in
  (back, match sent with | Ok -> true | Err _ -> false)

(* The first 1,000 bytes of m and the next 1,000, by two tasks at once. *)
let save_both (p : borrowed pool) (m : moved part) (x : borrowed [u8]) (y : borrowed [u8]) : (part, bool) @suspends
  requires m.size = 2000 && len x = 1000 && len y = 1000
= let (a, b) = split m 1000 in
  match T.spawn (save p a x) with
  | Err f -> (let (a1, _) = T.run f in (join a1 b, false))
  | Ok t ->
    let (b1, right) = wait (save p b y) in
    let (a1, left) = wait (T.join t) in
    (join a1 b1, left && right)
```

- **A call takes a [part](#one-file-several-writers) and gives it back.** Whoever has a part is alone with those bytes, so two tasks never write one byte, and nobody reads what another task still writes. That `join` gets two neighbours back is proved from what `save` promises.
- **`write_part` writes all of its buffer** to the first bytes of the part, and **`read_part` fills its buffer** or stops where the file ends, and says how many bytes there were. A buffer longer than the part is a failed goal.
- **A failure gives the part back too**, beside `System e` for what the system said, or another `trouble` when the pool could not run the job.

[The test](../tests/std/Inputs/io_files_run.pia) writes the halves of a file from two tasks and reads them back in two others.

### Cancelling a task

A task is asked to stop, not killed. `Pia.Task.Cancel.make ()` is a token, any number of tasks may borrow it, and `cancel` tells them all:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Cancel.pia
```

<!-- example: stopping.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks { run, spawn, join }
import Pia.Task.Cancel.Cancels { token, cancelled, cancel, pause_or }

let count_to (n : u32) (stop : borrowed token) : result u32 cancelled @suspends
  ensures (match result with | Ok k -> k = n | Err _ -> true)
= let i : mutable u32 = 0 in
  let on : mutable bool = true in
  while on && i < n
    invariant i <= n
    decreases (if on then n - i + 1 else 0)
  do
    match wait (pause_or stop) with
    | Ok -> i <- i + 1
    | Err _ -> on <- false
  done;
  if on then Ok i else Err Cancelled

let first_of (stop : borrowed token) : result u32 cancelled @suspends
  ensures (match result with | Ok k -> k = 10 | Err _ -> true)
= match spawn (count_to 1'000'000 stop) with
  | Err long -> (cancel stop; match run long with | _ -> Err Cancelled)
  | Ok long ->
    let short = wait (count_to 10 stop) in
    cancel stop;
    match wait (join long) with
    | _ -> short
```

- **A task stops where it looks.** `check stop` fails with `Cancelled` once the token is cancelled, `is_cancelled stop` says whether it is, and `pause_or stop` is `pause` and then `check`, so a long loop lets the others run and sees the token in one step. The function's own `ensures` says what holds when it was cancelled.
- **Nothing it owns is lost.** The task leaves by its own code, so what it holds is dropped or handed back as on any other path, and `join` still returns what it returned.
- **The token outlives those that look at it.** It is lent to each task until the task is joined, so dropping it before then is an error.
- **It works between threads.** What the token holds is an [atomic cell](codegen.md#atomics), so it is `Sendable` and `Shareable`. What the caller wrote before `cancel` is there for a task that sees it.

### Channels between tasks

`Pia.Chan` moves values from one task to another. `make<t> n` gives the two ends of a channel with room for `n` values: any number of tasks send, and one receives. `send` waits while there is no room and `recv` while there is nothing:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Ring.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Chan.pia
```

<!-- example: counting.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks { run, spawn, join }
import Pia.Chan.Chans { make, send, recv, close, sender, receiver }

(* Sends 0, 1, ... and closes its end. Stops early when nobody listens. *)
let count (tx : moved sender u32) (n : u32) : unit @suspends
= let on : mutable bool = true in
  for i in 0 .. n do
    if on then
      (match wait (send tx i) with
       | Ok -> ()
       | Err _ -> on <- false)
  done;
  close tx

(* Adds what arrives until the last sender is closed, 1'000 values at most. *)
let add_up (rx : moved receiver u32) : u32 @suspends
= let sum : mutable u32 = 0 in
  let on : mutable bool = true in
  for i in 0 .. 1'000 do
    if on then
      (match wait (recv rx) with
       | Ok x -> sum <- sum +| x
       | Err _ -> on <- false)
  done;
  close rx;
  sum

let both () : u32 @suspends
= match make<u32> 4 with
  | Err _ -> 0
  | Ok { tx; rx } ->
    match spawn (count tx 100) with
    | Err late -> (close rx; run late; 0)
    | Ok counting ->
      let sum = wait (add_up rx) in
      wait (join counting);
      sum
```

- **What is sent is the receiver's.** `send` takes a `moved` value, so the sender can no longer reach it and nobody races on it. The value is `Sendable`, and borrows only from the program: a view of the sender's own array is refused, since that task may end first. A value with something to say, such as a box that is full, is a record whose `where` says it.
- **Each end learns when the other is closed.** Both are `@linear`, so every path closes them. When the last sender is closed and all it sent has been received, `recv` returns `Err Closed`. When the receiver is closed, `send` gives the value back, `Err x`, also to a task that was waiting for room. What was sent and not received is dropped with the channel.
- **More senders.** `clone tx` is another sender, closed on its own, and tasks may also borrow one sender between them. A receiver is for one task at a time, so lending it to a spawned task is an error.
- **From two at once.** `wait (select a b)` waits for either of two receivers, and gives `First x`, `Second y`, or `Neither` once both channels have ended. When both have values it takes from each in turn, so a busy channel cannot hold back a quiet one.
- **First come, first served.** Values arrive in the order they were sent, and tasks that wait for room get it in the order they came. Waiting takes no memory: a task stands in line through its own frame, and the values lie in the block that `make` allocated.
- **Nothing in it is trusted.** The values are in a proved ring, `Pia.Task.Ring`. Who may use the channel's memory, and when it ends, is what `Pia.Task.Nook` says, and [`Nook.lean`](https://github.com/pia-language/pia-lang/blob/main/tests/lean/Nook.lean) proves its rules: the memory stays until both ends are closed. What is trusted is that each function of that small module does the one step the Lean file gives it, which the [trust report](verifier.md) lists.

### Locks that own their data

A lock in `Pia.Sync` owns what it guards. The only way to reach the data is to hand `lock` a function, which gets it to change and cannot keep it, so no code can forget the lock. What the data's type says of itself, its `where`, holds whenever nobody has the lock:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sync/Handover.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sync.pia
```

<!-- example: slots.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks { spawn, join, run }
import Pia.Sync.Locks { mutex, mutex_of, lock, into_inner }

(* The lock's promise: it holds whenever nobody has the lock. *)
let pool = type { free : u32; used : u32 } where free <= 8 && used <= 8 && free + used = 8

let take (slots : borrowed mutex pool) : bool @suspends
= wait (lock slots (let (p : inout mutable pool) : bool =>
    if p.free > 0 then (p <- { free = p.free - 1; used = p.used + 1 }; true)
    else false))

let two_tasks () : u32 @suspends
= match mutex_of { free = 8; used = 0 } with
  | Err _ -> 0
  | Ok slots ->
    (match spawn (take slots) with
     | Err late -> (let _ = run late in ())
     | Ok other ->
       (let mine = wait (take slots) in
        let theirs = wait (join other) in ()));
    let left : pool = into_inner slots in
    left.used
```

- **The type is the lock's invariant.** The function may assume `free + used = 8` and has to leave it so. Without `used = p.used + 1` the proof fails, with a counterexample.
- **Nobody waits while they have a lock.** The function is a lambda, and those cannot `wait`, so a lock is given back soon. Taking another lock would be a wait too, so no two tasks can each hold what the other wants, and locks need no order that the program declares.
- **`lock2 a b f` takes two**, for a payment between two accounts. It always takes them in the same order. They must be different locks, which `if a.data.at = b.data.at then ... else ...` settles.
- **`rwlock_of x` makes a lock for many readers.** `read l f` runs beside other readers and lends the data to `f`. `write l f` runs alone.
- **First come, first served.** Each task draws a number and is served in that order, a writer among readers too, so none is overtaken for ever. Waiting stops the task and not its thread.
- **The lock is `@linear`.** `into_inner` ends it and gives the data back, once no task borrows it. A lock on a box or a map is fine, and what it holds is `Sendable`.
- **The lock trusts nothing.** That only the task whose turn it is reaches the data follows from the layer below it, which is proved for any number of tasks ([Writing a lock](#writing-a-lock)).

### Locks between threads

A lock of `Pia.Sync` makes a task wait, so only tasks can take one. `Pia.Sync.Spin` has locks for code that is no task, such as an iteration of a `spread`. A thread that finds one taken tries again until it is free, so they are for a few steps at a time. Each has a level, which is the last part of its type:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sync/Handover.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sync/Spin.pia
```

<!-- example: ledger.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Sync.Spin.Spins { spin_mutex, spin_of, lock, into_inner }

let count = type { n : u64 }
let books = type { sales : u64; items : u64 } where sales <= items

(* A lock of level 2, taken under one of level 1. *)
let sell (day : borrowed spin_mutex books @level(1)) (all : borrowed spin_mutex count @level(2)) : unit
= lock day (let [borrowed all] (b : inout mutable books) : unit =>
    if b.items < 1'000'000 then (
      b <- { sales = b.sales + 1; items = b.items + 1 };
      lock all (let (c : inout mutable count) : unit => c.n <- c.n +| 1)))

let busy (n : usize) : u64
= match spin_of<@level(1)> { sales = 0; items = 0 } with
  | Err _ -> 0
  | Ok day ->
    match spin_of<@level(2)> { n = 0 } with
    | Err _ -> (let { sales; _ } = into_inner day in sales)
    | Ok all ->
      spread i in 0 .. n do sell day all done;
      let { sales; _ } = into_inner day in
      let { n = sold } = into_inner all in
      sold
```

- **Levels only go up.** What runs under a lock may take only locks of higher levels. So two threads cannot each hold what the other wants. piac follows the calls, through functions and across modules, and refuses the program otherwise:

<!-- example: back.pia -->
<!-- expect: fail -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Sync.Spin.Spins { spin_mutex, lock }

let count = type { n : u64 }

let wrong (a : borrowed spin_mutex count @level(1)) (b : borrowed spin_mutex count @level(2)) : unit
= lock b (let [borrowed a] (y : inout mutable count) : unit =>
    lock a (let (x : inout mutable count) : unit => x.n <- 0))
```

```console
$ piac --verify --iface-path=. back.pia
back.pia:7:5: error: this runs under the lock of level 2 that 'Pia.Sync.Spin.lock' takes, and it calls 'Pia.Sync.Spin.lock', which takes one of level 1; a function under a lock must end soon and take only locks of higher levels, so that no two threads wait for each other
      lock a (let (x : inout mutable count) : unit => x.n <- 0))
      ^
```

- **An exported function says what it takes.** Its interface has `@acquires(n)` after its type, where `n` is no higher than any level it takes, as in `let sell : (id : u32) -> unit @acquires(1)`. piac says which number to write if it is missing. A function that is exported with its definition, such as a generic one, needs none, and neither does `main`, which nothing imports.
- **`lock2 a b f` takes two of one level**, always in the same order. They must be different locks, so it requires `a.data.at <> b.data.at`.
- **What runs under a lock ends soon.** It cannot `wait`, call a function that is [`@blocking`](codegen.md#foreign-functions), start a `spread`, or call through a function reference or a box, since piac does not know what that would take.
- **A function of another module may keep a box and call it.** An importer is not told what the boxed function takes, so a module that does that should give its function `@acquires(n)` with the lowest level it allows.
- **The rest is as for a `mutex`**: the type's `where` is what the lock promises, the lock is `@linear`, and what it holds is `Sendable`.
- **The lock trusts nothing.** That one thread at a time reaches the data follows from the layer below, which the next section shows. [`tests/orders/spin.pia`](../tests/orders/spin.pia) also runs three threads that take one lock in [every order](#every-order).

### Writing a lock

`Pia.Sync.Handover` is the layer that the locks of `Pia.Sync` and `Pia.Sync.Spin` are written on, for code that needs a lock of its own kind. This one serves threads in the order in which they came:

<!-- example: line.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Sync.Handover.Handovers { desk, desk_of, number, draw, stay, take_turn, end_turn, close_desk }

(* Runs f on the data, once every thread that came before has had it. *)
let in_turn (t : type) (d : borrowed desk t) (f : (it : inout mutable t) -> unit) : unit
= let mine : mutable number = draw d in
  stay d mine;
  let (pen, x) = take_turn d mine in
  let it : mutable t = x in
  f it;
  end_turn d pen it

let count = type { n : u64 }

let visits (n : usize) : u64
= match desk_of { n = 0 } with
  | Err _ -> 0
  | Ok d ->
    spread i in 0 .. n do
      in_turn d (let (c : inout mutable count) : unit => c.n <- c.n +| 1)
    done;
    let last : mutable number = draw d in
    stay d last;
    let (pen, c) = take_turn d last in
    close_desk d pen;
    c.n
```

- **`draw` gives a number**, and `stay` waits until it is called. `take_turn` then gives the data, and with it a `pen`, the right to give the data back and call the next number.
- **Only a number that was called may take the data.** `take_turn` requires `mine.up`, which `stay` promises, and so does `called` where it is true. So `take_turn` never waits, and code that leaves out `stay` is a failed goal, not a thread that is held. Only whoever has the number can take its turn, so `up` stays true, whatever other threads do meanwhile.
- **Numbers and pens are `@linear`, and only a desk makes one.** So a thread cannot leave without giving the data back, give it back twice, or do so at another desk. Each of these is an error:

<!-- example: leaves.pia -->
<!-- expect: fail -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Sync.Handover.Handovers { desk, number, draw, stay, take_turn }

let count = type { n : u64 }

let peek (d : borrowed desk count) : u64
= let mine : mutable number = draw d in
  stay d mine;
  let (pen, c) = take_turn d mine in
  c.n
```

```console
$ piac --verify --iface-path=. leaves.pia
leaves.pia:8:8: error: 'pen' has the @linear type Pia.Sync.Handover.pen, so it must be consumed on every path out of its scope, by passing it as 'moved' or returning it; nothing consumes it
    let (pen, c) = take_turn d mine in
         ^
```

- **A `slot` is the same without numbers**: `take` gives its data to whichever thread comes first, with a `gap`, which `put` fills again. `Pia.Sync.Spin` keeps its data in one.
- **A `board` is a desk that many may read at once.** `stay_to_read` waits until a number may read, and `start_read` then gives a `glass`, through which `look` lends the data until `end_read` takes the glass back. `stay_to_write` waits until all earlier numbers are done, and `start_write` then gives the data and a pen. `Pia.Sync`'s `rwlock` keeps its data on one.
- **To wait without holding the thread**, ask `called`, or `may_read` and `may_write`, and `wait pause` between. That is how the locks of `Pia.Sync` wait, and since they then take the data with a number that was called, a task that waits for a lock is proved not to hold its thread.
- **The proof is for any number of threads.** [`Handover.lean`](https://github.com/pia-language/pia-lang/blob/main/tests/lean/Handover.lean) proves that one thread at a time has the data, or several that only read it, that each knows of every earlier write to it, and that while a thread waits for its number, another can go on. It counts with loads that see old values, as the memory model allows.
- **The steps are read from the code.** [`Slot.lean`](../tests/lean/Slot.lean), [`Desk.lean`](../tests/lean/Desk.lean) and [`Board.lean`](../tests/lean/Board.lean) start from what the memory model says of a run. They prove that no two threads race for the data, however many there are, if each call takes the steps that they list for its function. Those are then compared with the steps of the compiled functions, which `piac --every-order --calls` writes down as it runs a small program in every order.
- **What is still trusted** is that a call does with other numbers what it does with those of the small programs.

### Events, permits and barriers

`Pia.Sync.Signal` has three more things that a task can wait for. Here three tasks share two permits, so at most two of them are at work at once:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sync/Signal.pia
```

<!-- example: permits.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks { spawn, join, run, pause }
import Pia.Sync.Signal.Signals { semaphore, make_semaphore, acquire, release, close }

let fetch (slots : borrowed semaphore) (n : u32) : u32 @suspends
= let p = wait (acquire slots) in
  wait pause;
  release p;
  n

let three () : u32 @suspends
= match make_semaphore 2 with
  | Err _ -> 0
  | Ok slots ->
    let sum = (match spawn (fetch slots 1) with
      | Err late -> run late
      | Ok a ->
        (match spawn (fetch slots 2) with
         | Err late -> let x = run late in x +| wait (join a)
         | Ok b -> let mine = wait (fetch slots 3) in
                   let x = wait (join a) in
                   mine +| x +| wait (join b))) in
    close slots;
    sum
```

- **A permit has to be released.** It is `@linear`, so a path that forgets it is an error, and it borrows its semaphore, which so cannot be closed while one is out. Unlike a lock, a permit may be held across a `wait`.
- **A wake hands over what was waited for.** A permit that comes back goes to the first task in line, so none that is woken finds that another was quicker, and none is overtaken for ever.
- **An `event` happens once, for all.** `set e` lets every task in `until e` go on, and those that come later do not wait. `clear e` starts over. An event with a `mutex` beside it does what a condition variable does, and no wake is lost: whoever comes after `set` sees that it is set.
- **A `barrier` for n tasks** holds each one in `arrive b` until all n have come. It gives `true` to the last, which can then do what one task has to do, and it is ready for the next round.
- **Nothing in it is trusted.** It is written on `Pia.Task.Nook`, which says who may use the memory and when it ends. [`Nook.lean`](https://github.com/pia-language/pia-lang/blob/main/tests/lean/Nook.lean) proves its rules.

### Promises

`make_promise` gives a promise and its future. One task keeps the promise, with a value it moves in, and others wait for it:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sync/Promise.pia
```

<!-- example: reply.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks { spawn, join, run, pause }
import Pia.Sync.Promise.Promises { promise, make_promise, keep, take }

(* A request with the way to answer it. *)
let request = type { n : u32; reply : promise u32 } @linear

let serve (r : moved request) : unit @suspends
= let { n; reply } = r in
  wait pause;
  keep reply (n +| 1)

let ask (n : u32) : u32 @suspends
= match make_promise<u32> with
  | Err _ -> 0
  | Ok { promise = reply; future = answer } ->
    (match spawn (serve { n = n; reply = reply }) with
     | Err late -> run late
     | Ok serving -> wait (join serving));
    wait (take answer)
```

- **A promise is kept.** It is `@linear`, so a task that has one gives a value on every path. No one who waits finds that the promise was dropped, and `take` has no error to handle.
- **`take f` ends the future** and gives the value to one task. `read f g` runs `g` on it and leaves it there, for any number of tasks.
- **`once` is a value set at most once**, by whichever task is first. `offer o x` sets it, or gives `x` back. `read o g` waits until it is set. `read_or o make g` does not wait: it makes the value if there is none. While `g` runs, the value may be read again.
- **Nothing in it is trusted**, as with channels and events. A promise and its future each have a hold on one `Pia.Task.Nook`, and whichever goes last ends it.

### Green threads

A function that waits is compiled to one frame, so it and everything between it and the `pause` carry `@suspends`. A **green thread** is a task with a stack of its own instead. Its body is an ordinary function that takes a `fibre`, and any function it passes the fibre to, any number of calls deep, can stop the task ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)).

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Fibre.pia
```

<!-- example: green.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Mem.Alloc.Allocators
import Pia.Task.Tasks { pause }
import Pia.Task.Fibre.Fibres { fibre, run, spawn, join, rest, await }

(* Primes below n, letting the others run after each candidate. *)
let is_prime (n : u32) : bool
= let d : mutable u32 = 2 in
  let prime : mutable bool = n >= 2 in
  while prime && d < n invariant d >= 2 decreases n - d do
    (if n % d = 0 then prime <- false);
    d <- d + 1
  done;
  prime

let primes (k : borrowed inout mutable fibre) (n : u32) : u32
= let count : mutable u32 = 0 in
  for i in 0 .. n do
    (if is_prime i then count <- count +| 1);
    rest k
  done;
  count

let doubled (n : int{0..1000}) : u32 @suspends
  ensures result = 2 * n
= wait pause; 2 * n

let both (k : borrowed inout mutable fibre) : u32
= match spawn (let (k : borrowed inout mutable fibre) : u32 => primes k 100) with
  | Err _ -> 0
  | Ok other ->
    let mine = primes k 10 in
    let theirs = join k other in
    mine +| theirs +| await k (doubled 10)

let main () : i32
= match run (let (k : borrowed inout mutable fibre) : u32 => both k) with
  | Err _ -> 1
  | Ok n -> if n = 4 + 25 + 20 then 0 else 2
```

- **The stack is large enough.** `spawn` reads the depth of the body's code from the object, as `Pia.Coro.make` does, so a body with no such number does not compile. For a recursion, `spawn_deep` takes a record with `room g`, the bytes that `apply g k` needs, and proves the bound.
- **One block of memory.** The stack, the result and the task's place in the queue are in one block of the default heap, so `spawn` can fail, `Err OutOfMemory`, and nothing after it does.
- **Both kinds of task take turns in one queue.** `await k (g a)` runs a function that waits on this green thread's stack and gives what `g` promised. `join k h` also takes the handle of a task that `Pia.Task.spawn` started, with its `ensures`. A function that waits joins a green thread with `wait (joined h)`.
- **Every green thread is joined, once.** Its handle is `@linear`, and what its body borrows stays lent for as long as the handle lives. `join` gives the body's result but not a contract about it: a body that has something to prove to its caller is a function that waits, or returns a type that says it.

Choose a function that waits when the stops are in the function itself or a few calls down, since its frame holds only what it still needs and no stack is made. Choose a green thread when the code that stops is deep in a recursion, or behind functions that should not have to say that they wait. One OS thread runs them all. The next section has those that several run.

### Green threads on several OS threads

`Pia.Task.Crew` runs green threads on several OS threads at once, its workers. A body takes a `hand` where one of `Pia.Task.Fibre` takes a `fibre`, and any function that it passes the hand to can stop the task. The task goes on with whichever worker has time for it.

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Bell.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Deque.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Finish.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Idle.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Inbox.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Turns.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Shared.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Board.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Line.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Net.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew.pia
```

<!-- example: crew.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Mem.Alloc.Allocators
import Pia.Task.Crew.Crews { hand, run, spawn, join, rest }

let total (k : borrowed inout mutable hand) (xs : borrowed [u32]) : u64
= let s : mutable u64 = 0 in
  for i in 0 .. len xs do
    s <- s +| xs.[i];
    (if i % 1024 = 0 then rest k)
  done;
  s

(* Each half in a task of its own, or here if there is no memory for one. *)
let halves (k : borrowed inout mutable hand) (xs : borrowed [u32]) : u64
= let m = len xs / 2 in
  let low = xs.[0 .. m] in
  let high = xs.[m .. len xs] in
  match spawn k (let [borrowed low] (k : borrowed inout mutable hand) : u64 => total k low) with
  | Err _ -> total k xs
  | Ok other ->
    let mine = total k high in
    mine +| join k other

let main () : i32
= let xs : [u32; 6] = [1; 2; 3; 4; 5; 6] in
  match run 4 (let [borrowed xs] (k : borrowed inout mutable hand) : u64 => halves k xs) with
  | Err _ -> 1
  | Ok n -> if n = 21 then 0 else 2
```

- **What a task uses after a stop is `Sendable`.** A call that is lent the hand may come back on another OS thread. So piac looks at each such call, and refuses the program if the function uses a value after it that belongs to one thread, such as the yielder of a generator it runs in. A value that is done with before the call may be of any type. The check is within one function, because its caller lent the hand too and is asked the same. What a task captures and returns is `Sendable` as well, which `spawn` asks.
- **No task waits while a worker sleeps.** A worker takes from the front of its own queue. When that is empty it takes half of another's, and it sleeps when it finds nothing. A task that is queued wakes one sleeper, unless a worker is looking for tasks already.
- **No task is kept from its turn**{ #every-turn }. Queues are first in, first out. A task that was waiting for another runs as soon as that one ends, three such in a row at most, and one turn in 61 goes to the queue that all workers share. A worker with room moves some of that queue behind its own tasks as well. A task that finds its locks free and its sockets full never has to wait, so it lets the others run after 128 such calls. The worker asks [`Pia.Task.Turns`](../lib/Pia/Task/Turns.pia) whose turn it is, and there it is proved that a task with `p` others before it in a worker's queue runs within `8 * (p + 1) + 8 * (p / 60) + 19` of that worker's turns, whatever the others do.
- **Who waits, waits on its own stack.** A function that other modules call, that takes a `hand` to write and no type parameter, states how much stack it needs, as in `costs stack <= 4096`. It runs on the stack of the task that calls it, which has to be made large enough, and compiling the module checks the number. A call of one that states nothing is an error.
- **A state of the module's own is out of reach**, unless every thread may use it: one that is [`@locked`, `@per_thread` or of atomic cells](tour.md#module-state). `spawn` refuses a body that uses any other.
- **A signal is handled on a stack of its own.** Each worker has one of 64 KiB while the crew runs, unless its thread had one before, and so does the thread that runs green threads. A handler that is installed with `SA_ONSTACK` runs there, so the stack of a task has room for the task and no more.
- **`run n g` is one of the workers itself**, and starts `n - 1` OS threads. `Pia.Sys.Thread.cores ()` is how many can run at once. It is `Err` if it has no memory or cannot start them all, and then `g` did not run.
- **It is trusted** for its queues, as `Pia.Sys.Thread` is. That each worker's own queue gives a task to one worker only is proved for any number of them ([`Deque.lean`](../tests/lean/Deque.lean)). The orders in which workers can meet are searched by the tests of `Pia.Task.Deque`, `Pia.Task.Shared`, `Pia.Task.Idle`, `Pia.Task.Inbox` and `Pia.Task.Finish`.

#### Tasks that stay in one OS thread { #tasks-that-stay }

A generator, a coroutine or a slice of a file's bytes belongs to one thread, so a task that keeps one over a stop cannot move. `spawn_local` starts a task that the worker which starts it runs from beginning to end. Its body takes a `local`, which is no `hand`. For whatever takes a hand, `with_hand` lends it one:

<!-- example: crew_local.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Mem.Alloc.Allocators
import Pia.Coro.Coroutines { yielder, make, resume, yield, cancel }
import Pia.Coro.Step.Steps { step }
import Pia.Task.Crew.Crews { hand, local, run, spawn_local, with_hand, join, rest }

let odd (y : borrowed inout mutable yielder u64 u8) (x : moved u8) : u64
= for i in 0 .. 100 do
    (match yield y (i * 2 + 1) with | Ok _ -> () | Err _ -> ())
  done;
  0

(* Its generator outlives each stop. *)
let add_odds (l : borrowed inout mutable local) (n : u64) : u64
= match make (let (y : borrowed inout mutable yielder u64 u8) (x : moved u8) : u64 => odd y x) with
  | Err _ -> 0
  | Ok made ->
    let g : mutable = made in
    let sum : mutable u64 = 0 in
    for i in 0 .. n do
      (if g.live then
        (match resume g 0u8 with
         | Yielded x -> sum <- sum +| x
         | Done _ -> ()));
      with_hand l (let (k : borrowed inout mutable hand) : unit => rest k)
    done;
    cancel g;
    sum

let start (k : borrowed inout mutable hand) : u64
= match spawn_local k (let (l : borrowed inout mutable local) : u64 => add_odds l 10) with
  | Err _ -> 0
  | Ok h -> join k h

let main () : i32
= match run 4 (let (k : borrowed inout mutable hand) : u64 => start k) with
  | Err _ -> 1
  | Ok n -> if n = 100 then 0 else 2
```

With `spawn` and a `hand` piac refuses `add_odds`, since the generator is used after a stop. What such a task returns is still `Sendable`, because the task that joins it may be in another thread by then. No other worker takes tasks that stay, so use them for what cannot move and not to place work. Each other pick of a worker looks among them first, and a task that another thread lets go on comes back through its worker's inbox.

The locks and channels of `Pia.Sync` and `Pia.Chan` are for tasks of one OS thread. Tasks of a crew have their own, which take the hand:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Lock.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Chan.pia
```

<!-- example: crew_chan.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Mem.Alloc.Allocators
import Pia.Task.Crew.Crews { hand, run, spawn, join }
import Pia.Task.Crew.Lock.Locks { mutex, mutex_of, lock, into_inner }
import Pia.Task.Crew.Chan.Chans { sender, receiver, make, send, recv, close }

let squares (k : borrowed inout mutable hand) (s : moved sender u64) : u64
= for i in 1 .. 101 do
    match send k s (i * i) with | Ok -> () | Err _ -> ()
  done;
  close k s;
  100

(* Adds what arrives to a sum that others may reach too. *)
let gather (k : borrowed inout mutable hand) (r : borrowed receiver u64) (sum : borrowed mutex u64) : unit
= let more : mutable bool = true in
  for i in 0 .. 1000 do
    if more then
      (match recv k r with
       | Ok x -> lock k sum (let [x] (s : inout mutable u64) : unit => s <- s +| x)
       | Err _ -> more <- false)
  done

let both (k : borrowed inout mutable hand) : u64
= match mutex_of<u64> 0 with
  | Err x -> x
  | Ok sum ->
    ((match make<u64> 8 with
      | Err _ -> ()
      | Ok e ->
        let { tx; rx } = e in
        match spawn k (let [moved tx] (k : borrowed inout mutable hand) : u64 => squares k tx) with
        | Err body -> (close k rx; let _ = body k in ())
        | Ok h ->
          gather k rx sum;
          close k rx;
          let _ = join k h in ());
     into_inner sum)

let main () : i32
= match run 2 (let (k : borrowed inout mutable hand) : u64 => both k) with
  | Err _ -> 1
  | Ok n -> if n = 338350 then 0 else 2
```

- **A lock is handed on, not let go.** The task that is done gives it to the one that has waited longest, which runs at once in its place. So nobody overtakes, and each time the lock is given back one task wakes, not all.
- **A task that waits takes no memory** beyond its own stack, and its worker runs others. A task that wakes another runs that one next on the same worker, whose cache has what the two share. A chain of them makes way for the rest after three.
- **A function under a lock cannot wait**, since it is not given the hand, so a task never stops with a lock taken.
- **A channel ends from both sides.** `recv` is `Err Closed` once every sender is closed and all they sent is received. `send` gives its value back once the receiver is closed.
- **A task need not wait.** `offer` gives the value back if there is no room for it now, and `poll` tells `Not_yet` from `Never`. `close_with k r f` hands `f` each value that was sent and not received, where they cannot just be dropped: a stream, or a promise.
- **`spawn` gives the body back** when it has no memory for a stack, so what the body owns, such as the sender above, is not lost: call it to run it here.

#### Functions that wait, as tasks of a crew { #functions-that-wait-in-a-crew }

A green thread has a stack. A [function that waits](tour.md#functions-that-wait) needs none: its task is a frame of a size known at compile time. `Pia.Task` runs such tasks on one OS thread, and `Pia.Task.Crew.Frames` has the workers of a crew run them, beside green threads and in the same queues:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Frames.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Frames/Chan.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Frames/Lock.pia
```

<!-- example: crew_frames.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks
import Pia.Task.Crew.Chan.Chans { sender, receiver, make }
import Pia.Task.Crew.Frames.Frames { run, spawn, join, in_place }
import Pia.Task.Crew.Frames.Chan.Chans { send, recv, close }

let squares (tx : moved sender u64) (n : int{0..1000}) : unit @suspends
= for i in 0 .. n do
    let _ = wait (send tx (i * i)) in ()
  done;
  close tx

let sum (rx : moved receiver u64) : u64 @suspends
= let s : mutable u64 = 0 in
  let more : mutable bool = true in
  let left : mutable u64 = 1'000'000 in
  while more && left > 0
    decreases left
  do
    left <- left - 1;
    match wait (recv rx) with
    | Ok x -> s <- s +| x
    | Err _ -> more <- false
  done;
  close rx;
  s

let both () : u64 @suspends
= match make<u64> 4 with
  | Err _ -> 0
  | Ok ends ->
    let { tx; rx } = ends in
    match spawn (sum rx) with
    | Err f -> (close tx; wait (in_place f))
    | Ok adder ->
      wait (squares tx 5);
      wait (join adder)

let main () : i32
= match run 4 (both) with
  | Err f -> (let _ = Pia.Task.run f in 1)
  | Ok n -> if n = 30 then 0 else 2
```

- **`run n (g a)`** runs `g a` and all that it spawns on `n` workers, and `spawn (g a)` starts a task beside the one that calls it. `wait (join h)` is what the task returned, with what its function's `ensures` says of it, and until then what it borrows stays lent.
- **No task reaches what belongs to one thread.** A task goes on with any worker, so its frame is `Sendable`, and piac looks into its body, and the bodies it waits for, for calls of what only one thread may use. `Pia.Chan`, `Pia.Sync` and `Pia.Io` are for the tasks of one thread, and a body that uses one is refused at that call.
- **Channels and locks are the crew's.** `Pia.Task.Crew.Frames.Chan` and `Pia.Task.Crew.Frames.Lock` work on the channels and locks above, so a green thread may be at the other end of the channel, or next in the line for the lock.
- **`spawn` gives a task back** when it has no memory for it. `wait (in_place f)` runs that one as part of the task that has it.
- **A green thread** joins such a task with `join_from k h`, and runs one itself with `in_place_from k (g a)`, which stops the green thread wherever `g` stops.
- **So are sockets, timers, events and promises.** `Pia.Task.Crew.Frames.Io` has `wait (read s buf)`, `wait (accept l)` and the others of `Pia.Task.Crew.Io`, `Pia.Task.Crew.Frames.Signal` waits for its events, semaphores and barriers, and `Pia.Task.Crew.Frames.Promise` for its promises. They take no hand. A frame may move while its task is stopped, so `buf` is lent to the task or comes from an allocator: piac refuses a slice of an array that the frame itself holds.

A `Pia.Task.Crew.Frames.Scope` is one handle for as many of them as a program starts, as [`Pia.Task.Scope`](#any-number-of-tasks) is on one thread:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Frames/Scope.pia
```

<!-- example: crew_frames_scope.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Tasks { pause }
import Pia.Task.Crew.Frames.Frames { run, in_place }
import Pia.Task.Crew.Frames.Scope.Scopes { scope, make_bounded, start, close }

let look_at (xs : [u32]) (i : u32) : unit @suspends
= wait pause

let look_at_all (xs : [u32]) (n : u32) : bool @suspends
= match make_bounded 8 with
  | Err _ -> false
  | Ok fresh ->
    let s : mutable scope = fresh in
    for i in 0 .. n do
      match wait (start s (look_at xs i)) with
      | Ok -> ()
      | Err f -> wait (in_place f)
    done;
    wait (close s);
    true
```

- **`make_bounded n`** lets at most `n` tasks exist at a time: `start` waits while there are that many, so whoever starts them goes no faster than they end. `make` has no such limit.
- **`make_in n m`** takes the tasks' memory from the allocator `m`, and `close` gives `m` back. Only the task that holds the scope calls the allocator, so it need not be one for several threads. It has to be `Sendable`, as `Pia.Mem.Heap.typed` is, since the holder goes on with any worker too.

#### Many tasks and what they tell each other { #many-tasks-of-a-crew }

A `scope` holds any number of tasks, so a program need not keep a handle for each. Closing it waits until all have ended. One made by `make_bounded n` has room for `n` tasks at a time, and `start` waits while it is full. So a producer goes no faster than its tasks end, and their stacks take no more memory than `n` of them do. Here a hundred tasks start, eight at a time, each asks for a value that the first of them makes, and the main one is told when all are done:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Scope.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Signal.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Promise.pia
```

<!-- example: crew_scope.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Core.Option.Optional
import Pia.Mem.Alloc.Allocators
import Pia.Task.Crew.Crews { hand, run }
import Pia.Task.Crew.Lock.Locks { mutex, mutex_of, lock, into_inner }
import Pia.Task.Crew.Scope.Scopes { scope, make_bounded, start, close }
import Pia.Task.Crew.Promise.Promises { once, make_once, read_or }

let rates = type { low : u64; high : u64 }

let load_rates () : rates = { low = 2; high = 3 }

let charge (k : borrowed inout mutable hand) (o : borrowed once rates) (sum : borrowed mutex u64) (units : u64) : unit
= let cost = read_or k o load_rates (let [units] (r : borrowed rates) : u64 =>
    @wrap (units * (if units < 50 then r.low else r.high))) in
  lock k sum (let [cost] (s : inout mutable u64) : unit => s <- s +| cost)

let charge_all (k : borrowed inout mutable hand) (o : borrowed once rates) (sum : borrowed mutex u64) : unit
= match make_bounded 8 with
  | Err _ -> ()
  | Ok made ->
    let s : mutable scope = made in
    for units in 0 .. 100 do
      match start k s (let [borrowed o, borrowed sum, units] (k : borrowed inout mutable hand) : unit =>
        charge k o sum units) with
      | Ok -> ()
      | Err _ -> charge k o sum units
    done;
    close k s

let total (k : borrowed inout mutable hand) : u64
= match mutex_of<u64> 0 with
  | Err x -> x
  | Ok sum ->
    (match make_once<rates> with
     | Err _ -> ()
     | Ok o ->
       charge_all k o sum;
       let _ = Pia.Task.Crew.Promise.into_inner o in ());
    into_inner sum

let main () : i32
= match run 4 (let (k : borrowed inout mutable hand) : u64 => total k) with
  | Err _ -> 1
  | Ok n -> if n = 13625 then 0 else 2
```

- **What a scope's tasks borrow stays lent until it is closed**, such as `o` and `sum` above. A scope is `@linear`, so it is closed on every path.
- **`until k e` waits for an event** that another task says has happened with `set k e`. All that wait then go on, queued as one piece of news, so a thousand tasks that wait for one event do not wake each worker a thousand times. The barrier and the promise do the same.
- **A permit is `@linear`**, so a task that `acquire`s one of a semaphore has to `release` it. Permits go to tasks in the order they came.
- **A promise is `@linear`** too, so whoever has it keeps it, and a task that waits for its future is not left waiting because a path forgot it. This does not say that tasks cannot wait for each other in a ring.

#### Sockets and time for a crew

`Pia.Task.Crew.Io` is the `Pia.Io` of a crew. Its functions take the hand in place of a loop, since the workers are the loop. This server gives each connection a task of its own, which owns the stream:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Io.pia
```

<!-- example: crew_echo.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Mem.Alloc.Allocators
import Pia.Sys.Net.Net { address, host }
import Pia.Task.Crew.Crews { hand, run, spawn, join }
import Pia.Task.Crew.Io.Ios { stream, listener, listen, address_of, accept, connect, read, write_all, close }

(* Sends back what comes, until the other side has ended. *)
let echo (k : borrowed inout mutable hand) (s : moved stream) : unit
= let buf : mutable [u8; 256] = zeros in
  let more : mutable bool = true in
  for i in 0 .. 1000 do
    if more then
      (match read k s buf with
       | Err _ -> more <- false
       | Ok n ->
         if n = 0 then more <- false
         else (match write_all k s buf.[0 .. n] with | Ok -> () | Err _ -> more <- false))
  done;
  close k s

let ask (k : borrowed inout mutable hand) (at : address) : u8
= match connect k at 1'000'000'000 with
  | Err _ -> 0
  | Ok s ->
    let said : [u8; 1] = [42] in
    let back : mutable [u8; 1] = [0] in
    (match write_all k s said with | Ok -> () | Err _ -> ());
    let n = read k s back in
    close k s;
    match n with | Ok _ -> back.[0] | Err _ -> 0

let both (k : borrowed inout mutable hand) (l : borrowed listener) (at : address) : u8
= match spawn k (let [at] (k : borrowed inout mutable hand) : u8 => ask k at) with
  | Err _ -> 0
  | Ok client ->
    (match accept k l with
     | Err _ -> ()
     | Ok s ->
       match spawn k (let [moved s] (k : borrowed inout mutable hand) : u8 => (echo k s; 0)) with
       | Err body -> let _ = body k in ()
       | Ok h -> let _ = join k h in ());
    join k client

let served (k : borrowed inout mutable hand) : u8
= match listen k { host = V4 0x7F00'0001; port = 0 } 16 with
  | Err _ -> 0
  | Ok l ->
    let n : u8 = (match address_of l with | Err _ -> 0 | Ok at -> both k l at) in
    close k l;
    n

let main () : i32
= match run 2 (let (k : borrowed inout mutable hand) : u8 => served k) with
  | Err _ -> 1
  | Ok n -> if n = 42 then 0 else 2
```

- **Each worker asks the system for its own sockets.** A socket belongs to the worker whose task first waited for it, and its news wakes that worker alone. When the task has moved to another worker, its socket follows. An idle worker sleeps once for its sockets, its timers and its bell, and a busy one looks for news every 61 turns, or every 488 while more than 128 tasks stand in its own queue. [`bench/pingpong`](performance.md#one-operation-at-a-time) compares such a server with Go's and Tokio's.
- **A call waits only if there is nothing to do yet.** It tries first, so a stream with bytes ready costs the system call and nothing more.
- **A new connection wakes one task** of those that wait in `accept`, and that one lets in the next, so a hundred tasks may wait for one listener.
- **`limit_to` ends a wait with `Timed_out`**, and `stop`, from any task, with `Stopped`.

#### TLS for a crew { #pia-tls }

[`Pia.Tls`](../lib/Pia/Tls.pia) puts TLS 1.3 on such a stream, with [BoringSSL](https://boringssl.googlesource.com/boringssl) for the protocol and the cryptography ([ADR 0151](adr/0151-tls-through-boringssl.md)). A `config` has a server's certificate and its key, both PEM text, or the authorities that a client trusts. `accept` and `connect` take a connection of `Pia.Task.Crew.Io`, shake hands over it, and give a `Pia.Tls.stream`:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Tls/Boring.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Tls/Session.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Tls.pia
```

<!-- example: crew_tls.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Crew.Crews { hand }
import Pia.Task.Crew.Io.Ios { listener }
import Pia.Tls.Session.Sessions { config, speech, for_server, forget }
import Pia.Tls.Tls { accept, receive, send, hang_up }

(* Sends back the first thing that a client says. *)
let echo_once (k : borrowed inout mutable hand) (c : borrowed config) (l : borrowed listener) : bool
  requires c.serves
= match Pia.Task.Crew.Io.accept k l with
  | Err _ -> false
  | Ok sock ->
    (* Five seconds for the handshake. *)
    match accept k c sock 5'000'000'000 with
    | Err _ -> false
    | Ok w ->
      let buf : mutable [u8; 1024] = zeros in
      let good = (match receive k w buf with
        | Err _ -> false
        | Ok n -> (match send k w buf.[0 .. n] with | Ok -> true | Err _ -> false)) in
      hang_up k w;
      good

(* With a certificate and its key, for clients that speak HTTP/2. *)
let serve (k : borrowed inout mutable hand) (l : borrowed listener) (certificate : [u8]) (key : [u8]) : bool
= match for_server certificate key Http2 with
  | Err _ -> false
  | Ok c -> let good = echo_once k c l in forget c; good
```

- **What both sides speak is settled in the handshake** (ALPN). With `Http2`, a handshake that does not settle on h2 fails, on either side. `Http2_or_1` takes HTTP/1.1 from a side that has no h2, and `chosen w` says which it was. `Anything` settles nothing.
- **A client checks who it talks to.** `for_client authorities speaks` and `connect k c sock "example.org\0" ns` accept only a server whose certificate is for that name and leads to one of those authorities. There is no way to leave the check out.
- **BoringSSL never waits.** It works on bytes in memory, under a lock, and the task reads and writes the socket with no lock held. One task may `receive` while another `send`s. A second sender waits until the whole buffer of the first is on its way.
- **A connection that is cut is an `Err`.** `receive` gives 0 only when the other side has said that it writes no more, since anybody between the two can close a socket.
- **Each call of BoringSSL is trusted, and its use is proved.** `--trust-report` lists the 38 of [`Pia.Tls.Boring`](../lib/Pia/Tls/Boring.pia). [`Pia.Tls.Session`](../lib/Pia/Tls/Session.pia), which has no sockets and never waits, proves that they get live objects and lengths within their buffers, and that each object is freed once. Use it alone for a loop of your own.

A program that uses these modules links BoringSSL, built with the prefix `bssl_bzl_` on its names. coal links the one that [comes with the toolchain](coal.md#programs-that-use-tls). In Bazel, say `cc_deps = ["@boringssl//:ssl"]` on the `pia_binary`. [The test](../tests/std/Inputs/tls_run.pia) has 16 connections at once, each with a task that sends beside one that receives.

#### Work that blocks a crew

A call that keeps its thread waiting would stop a worker, and every task that waits for it. So piac refuses a `@blocking` function wherever a task's `hand` is, as it does for a `fibre` or a `local`: `@waits` on their types says that who is lent one shares its thread. `Pia.Task.Crew.Offload` runs the call on another thread, as [`Pia.Io.Offload`](#work-that-blocks) does for tasks of one OS thread:

```console
$ piac --emit=interface --iface-path=. -o . lib/Pia/Task/Crew/Offload.pia
```

<!-- example: crew_flush.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Task.Crew.Crews { hand, run }
import Pia.Task.Crew.Offload.Offloads { pool, open_pool, offload, close_pool }

let fsync (fd : i32) : i32 @threadsafe @blocking
  ensures true
= extern "fsync"

(* Whether what was written to `fd` is on the disk. *)
let flushed (k : borrowed inout mutable hand) (p : borrowed pool) (fd : i32) : bool
= match offload k p (let [fd] (n : u32) : bool => fsync fd = 0) with
  | Ok ok -> ok
  | Err _ -> false

let flush (fd : i32) : bool
= let g = let [fd] (k : borrowed inout mutable hand) : bool =>
    match open_pool 4 with
    | Err _ -> false
    | Ok p -> let ok = flushed k p fd in close_pool k p; ok in
  match run 4 g with
  | Ok ok -> ok
  | Err _ -> false
```

What `Pia.Io.Offload` asks of a job and of the pool's end holds here too. [The test](../tests/std/Inputs/task_crew_offload_run.pia) has 1,000 tasks on four workers share four such threads.

#### What runs a spread { #pia-task-spread }

A [`spread`](tour.md#parallel-loops) may be anywhere, in a task or not. Its loop is a call of `Pia.Task.Spread`, which cuts the range into parts, eight for each worker, and starts on them itself. It puts the loop up on a board, `Pia.Task.Board`, where a worker that has no task to run finds it and takes parts too.

- **In a task, the crew's workers help.** When no part is left, the task waits for those that others are still on, and its worker runs other tasks meanwhile. The task goes on on the same worker, so a `spread` asks nothing of what the function holds.
- **On any other thread, a crew of the process's own helps.** The first such spread starts it, with one worker fewer than there are processors, and it sleeps when there is nothing to run.
- **Tasks come first.** A worker looks at the board only when no task can go on, and leaves the loop between two parts if one can.
- **A spread takes no memory.** What it needs is in the frame of the function that has it, and its stack is counted in that function's bound, 4,096 bytes with what `Pia.Task.Spread` calls. An iteration runs on its thread's own stack, as a C function does.
- **Eight can be on the board at once.** One more runs its iterations itself, in order.

Every program that `pia_binary` or coal builds has it linked. Elsewhere, link `libpia_spread.a` from the `lib/` beside `piac`: `cc -o prog prog.o -L$PIA/lib -lpia_spread -lpthread`.

### Fork and join

A reduction runs in parallel when its operation is a monoid: an associative `combine` with an `empty` on both sides. `Pia.Exec.reduce` cuts its input into parts, folds each part in its own iteration of a `spread`, then joins the parts in order, and its contract says the result is the sequential fold, `fold_map f xs 0 (len xs)`. That theorem is proved once in `Pia.Exec`, for every monoid. An instance proves only the laws, at its own type, from its `combine`'s contract. A type's `empty` is a value, a definition with no parameters, and it may be overloaded by its type, so every monoid in a program calls its own `empty`.

Its importer builds the interface first:

```console
$ piac --emit=interface -o . lib/Pia/Exec.pia
```

<!-- example: smallest.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Exec.Fork

let least = type u32

let combine (a : least) (b : least) : least
  ensures u32 result = (if u32 a < u32 b then u32 a else u32 b)
= if u32 a < u32 b then a else b

let empty : least = least (max u32)

let as_least (x : u32) : least = least x

let smallest (xs : [u32]) (cuts : out mutable [usize]) (parts : out mutable [least]) : least
  requires len cuts = len parts + 1 && len parts >= 1
  ensures result = Pia.Exec.fold_map as_least xs 0 (len xs)
= Pia.Exec.fork (len xs) cuts;
  Pia.Exec.reduce as_least xs cuts parts
```

`fork` writes the cut points, one more than the parts, and `reduce` fills `parts` before it joins them. A `combine` that breaks a law is refused where it is defined, naming the law: keeping the right-hand side, `combine a b = b`, is associative but has no right identity, so `the law 'right_id' of Pia.Exec.Monoid<last> holds` fails, and such a reduction stays a sequential loop. Senders and receivers are the same protocol as C++'s `std::execution`: `connect` a sender to a receiver, then `start_op` the operation, which calls exactly one of the receiver's `set_value`, `set_error` and `set_stopped`, or `run` a sender for its `result`.

### Every order of the threads { #every-order }

The solver proves what each function does whatever the other threads write. That a lock lets one thread in at a time is a claim about all of them together, and a test on real threads sees only the few orders that the machine happens to take. So write that claim as a function that takes `()` and returns a `bool`, and mark it `@anyorder`. `piac --test` runs it once for each way its threads' atomic reads and writes can meet under the memory model, [RC11](theories.md#the-memory-model-rc11). The claim holds if the function is true every time.

This one checks a ticket lock. The file is `@trusted` only because the function makes atomic cells out of plain words:

<!-- example: ticket.pia -->
<!-- source: tests/orders/ticket.pia -->
<!-- untested: //tests/orders:ticket_test proves and runs it -->
```ocaml
(* A ticket lock: each thread takes the next ticket and waits until it is its
   turn. Three threads each add one to a count that the lock guards, and none
   of the additions is lost. *)
@trusted

import Pia.Sys.Thread.Threads { spawn, join }

let enter (lock : borrowed [atomic u32]) : u32
  requires len lock = 3
= let mine = @wrap (atomic_add relaxed lock.[0] 1) in
  let left : mutable u64 = max u64 in
  while atomic_load acquire lock.[1] <> mine && left > 0
    decreases left
  do
    left <- left - 1
  done;
  mine

let leave (lock : borrowed [atomic u32]) (mine : u32) : unit
  requires len lock = 3
= atomic_store release lock.[1] (mine +| 1)

let count_one (lock : borrowed [atomic u32]) : unit
= if len lock = 3 then
    (let mine = enter lock in
     atomic_store relaxed lock.[2] (atomic_load relaxed lock.[2] +| 1);
     leave lock mine)

let program (lock : borrowed [atomic u32]) : bool
  requires len lock = 3
= match spawn (let [borrowed lock] (n : u32) : unit => count_one lock) 0 with
  | Err _ -> true
  | Ok a ->
    match spawn (let [borrowed lock] (n : u32) : unit => count_one lock) 0 with
    | Err _ -> (join a; true)
    | Ok b ->
      count_one lock;
      join a;
      join b;
      atomic_load relaxed lock.[2] = 3

let no_count_lost () : bool @anyorder
= let words : mutable [u32; 3] = zeros in
  program (cast words.[..])
```

In Bazel such a file is a test. The rule proves the file and what it imports, and then runs each `@anyorder` function in every order:

```python
load("//tools/piac:pia.bzl", "pia_anyorder_test")

pia_anyorder_test(
    name = "ticket_test",
    src = "ticket.pia",
    deps = ["//lib/Pia/Sys:thread"],
)
```

Without Bazel, `piac --test --iface-path=dir` runs it too. It takes the code of a module that the file imports from `dir`, where the library of a download has `Pia.Sys.Thread.bc` beside the interface. For a module of your own, compile it with `piac --emit=bc`, and give each one the program needs as `--test-link=thread.bc`; then those alone are linked. In an editor, `pia-lsp` runs the functions once their goals are proved, and marks one that fails with its order ([VS Code](getting-started.md#vs-code)). Every other build leaves an `@anyorder` function out, so it can stand beside the code it checks.

The test prints `'no_count_lost' is true in every order (6)`: three threads can take the lock in six orders. If `leave` stores `relaxed`, nothing orders one thread's addition before the next one's load, and the report is an order in which an addition is lost. It ends like this, where `a`, `b` and `c` are the three cells:

```text
  thread 2  tests/orders/ticket_relaxed.pia:11  reads 2 from b (acquire)
  thread 2  tests/orders/ticket_relaxed.pia:25  reads 1 from c (relaxed), not the 2 of thread 1
  thread 2  tests/orders/ticket_relaxed.pia:25  writes 2 to c (relaxed)
  thread 2  tests/orders/ticket_relaxed.pia:20  writes 3 to b (relaxed)
  thread 0  joins thread 2
  thread 0  tests/orders/ticket_relaxed.pia:39  reads 2 from c (relaxed)
```

- **What it finds.** An order in which the function is false, two threads that use one word of plain memory with nothing to say which is first, and threads that wait for each other for good. A program that aborts goes wrong too.
- **What it runs.** The code that `piac` makes, before LLVM optimises it, so the library's code is checked with the program's. Threads come from `Pia.Sys.Thread`, and from a `spread`, each iteration of which takes a thread of its own. A program that calls another foreign function is reported as not known. A thread that uses [`@per_thread`](tour.md#module-state) state may find what one that ended before it started left there, as it may when the program runs, and the search tries each way that can go. The states of the first thread are its own. Two threads that both make their first use of the heap take its shared pool's lock some eight times each, which makes more orders than the search gets through in minutes ([#2167](https://github.com/pia-language/pia-lang/issues/2167)).
- **What a pass says.** The function is true, with this many threads and these inputs. It says nothing about more threads. A pass is a check of one function, not a proved contract, and no certificate lists it.
- **Loops that wait.** A loop that reads again until another thread writes takes no turn that would change nothing, so a lock's loop does not make the search endless. The count `left` above, which only shows that the loop ends, does not matter, nor does calling `sched_yield` once in so many of them; a loop that counts its turns for another reason is run for each number of them. The search gives up after a million orders, or `--max-orders=<n>`, and a function that it did not finish does not pass.
- **Tasks too.** Each time [`Pia.Task`](#tasks-beside-each-other) picks the task that goes on, every task in the queue is tried, not only the one that has waited longest ([below](#every-turn)).
- **Relaxed loads.** Pia's memory model lets a `relaxed` load take effect after what its thread writes later, unless it is written `@ordered (atomic_load relaxed c)`. The search cannot run such an order. Where one could matter it names the load and the function does not pass; make the load `acquire` or `@ordered`.

Keep these functions as small as the claim allows: the number of orders grows very fast with the threads and with the atomic steps that each takes. `fails = "..."` on the rule makes a test of a file that must go wrong, with words that the report holds.

#### Every turn of the tasks { #every-turn }

Tasks on one thread cannot race, but what they do can still depend on which goes first. `run` is first in, first out, so a program may be right only because of the order in which it happened to spawn them. An `@anyorder` function that calls `run` is tried with every choice the queue could make:

<!-- example: tasks_early.pia -->
<!-- source: tests/orders/tasks_early.pia -->
<!-- untested: //tests/orders:tasks_early_test proves and runs it -->
```ocaml
(* Tasks that take turns in Pia.Task's queue (#81). `take` reads what `make`
   leaves for it, but does not wait for it. The queue is first in, first out,
   so a run of the program shows nothing: only the other order does. *)
import Pia.Task.Tasks { run, pause, spawn, join }

let made : mutable u64 = 0

let make () : unit @suspends = wait pause; made <- 7
let take () : u64 @suspends = wait pause; wait pause; made

let both () : bool @suspends
= made <- 0;
  match spawn (make ()) with
  | Err f -> run f; true
  | Ok a ->
    match spawn (take ()) with
    | Err f -> let _ = run f in wait (join a); true
    | Ok b ->
      let got = wait (join b) in
      wait (join a);
      got = 7

let made_before_taken () : bool @anyorder = run (both ())
```

It is true each time the program runs, and `piac --test` says that it need not be:

```text
'made_before_taken' failed: it is false, in this order:
  thread 0  tests/orders/tasks_early.pia:8  lets task 1 of the 2 in the queue go on
  thread 0  tests/orders/tasks_early.pia:9  lets task 1 of the 2 in the queue go on
  thread 0  tests/orders/tasks_early.pia:9  lets task 2 of the 2 in the queue go on
  thread 0  tests/orders/tasks_early.pia:9  lets task 2 of the 2 in the queue go on
To take this order again, write `run_deterministic 16402` for `run`.
```

Each line is a choice, with the line of the function that was picked. The last line gives a seed for [`run_deterministic`](#tasks-beside-each-other), which takes these turns in an ordinary program, so you can step through the order in a debugger. It is there when the function calls `run` once and starts no threads. The fix is to say what `take` needs: a [promise](#promises), a [channel](#channels-between-tasks), or the `join` of `make` before it. A wake-up that comes before anyone waits for it shows the same way. All tasks then wait, the queue ends the program, and the report says that `it aborts`.

- **The task that `run` was given** is one of those that take turns. After a `pause` it goes on before the others, or after any number of their turns, though `run` itself always gives them one.
- **`run_deterministic` tries the orders of some seeds.** Use it in a test of a large program, and `@anyorder` for a small one, where a pass covers them all.
- **A task that asks again and again**, with `wait pause` in a loop until another has done something, can go first any number of times, so the search stops at its limit and the function does not pass. Wait for an event or a promise instead.
