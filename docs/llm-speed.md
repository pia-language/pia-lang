# Matching llama2.c's speed

Dean set the gate for 0.1.0 on 2026-11-30 (ADR 0080, section 3): no tag until the proved `stories` command runs within 3% of llama2.c's `run.c`, built with `-O3 -ffast-math`, on his Apple M3, for both stories260K and stories15M, and generates the same text. When work on the gate started, Pia ran at 0.53 of `run.c` on stories260K and 0.71 on stories15M. At the end of the day it ran at 1.29 and 1.01, by median. This page covers how we measured, what changed along the way, and why the two programs now run at the speeds they do.

No change was made for the benchmark. Each one is a general optimisation, or a kernel written the way its maths allows, and every one is proved. The proofs did not get weaker: every activation is still proved finite and within its bound, and the weights are still checked when they load.

## How we measured

**The script.** `tools/llm/bench_stories.sh` fetches `run.c` at a pinned commit (`350e04fe`) and builds it with `cc -O3 -ffast-math`. Both programs then run greedily (`-t 0`) from the prompt "Once upon a time" for 256 steps. The script checks that the two texts are identical before it reports a speed, and the text matched in every round on this page. The commands are in [llm.md](llm.md#speed-against-llama2c).

**What is timed.** Two things, and the gate holds for both:

- **The rate.** Both rates count the same span: the tokens after the first, over the time after the first token. `run.c` starts its clock after its first forward pass, so its rate leaves out reading the checkpoint. `stories` calls back into C after each token, and its rate starts at the first callback.
- **The whole run.** The script also times each process from before it starts to after it exits, so loading the checkpoint, checking every weight, encoding the prompt and freeing everything count too. That is what a user waits for. [End to end](#end-to-end) below has those numbers and what it took to get there.

Before commit `bd89d24a`, `stories` timed the whole run, loading included, so part of the change between the first two rounds below comes from measuring the same span as `run.c`, not from speed. From then until commit `d002beef`, `stories` got its rate from a second, timed run after a one-step run, so it loaded the weights twice. The rates in the rounds table are right, but the whole run was slower than it needed to be.

**Noise.** The two programs' runs alternate, so a change in the machine's load falls on both. The script reports each program's best and median rate, and Pia's best over `run.c`'s best, with the median ratio in brackets. One run of stories15M takes about 0.3 s, but one of stories260K takes about 10 ms, and `run.c` reads its clock in whole milliseconds. So one stories260K run can only tell 10 ms from 11 ms, about 10%. Because of that, stories260K gets ten times as many runs as the `--runs` setting and stories15M three times. With `--runs 7`, that is 70 runs of each program on stories260K and 21 on stories15M. `run.c`'s best on stories260K is often a lone 25,500 tokens/s, which is a run its millisecond clock rounded down. So stories260K's median is the ratio to read.

**Machines.** The gate is on Dean's M3, an iMac with macOS 27. There, both binaries use 128-bit NEON vectors, the only vector width the M3 has. Each round was run on the iMac, building the branch with `bazel build -c opt //examples/llm:stories`; from round 6 on, the runs waited for the 1-minute load average to fall below 5 after the build. Spotlight and photo analysis were often running, so absolute rates move between rounds by a few percent on both sides.

We also ran a 4-core Intel Xeon cloud container between rounds, to check each change before it went to the M3. Its numbers are noisier, and it does not compare like with like: plain `cc -O3` on x86-64 uses only 128-bit SSE, and the Pia binary uses 256-bit AVX2. At the last commit, Pia's Xeon medians were 1.23 of `run.c` on stories260K and 1.42 on stories15M. Against `run.c` built with `-march=x86-64-v3`, which has the same vectors, they were 1.16 and 0.96, from 30 and 9 alternating runs. Only the M3 counts for the gate.

## Build times

Speed at run time is half of the comparison. `run.c` is one C file that clang compiles in a third of a second. `stories` is 17 Pia modules, and every goal in them is proved before any of them compiles. On the same M3, at commit `c19c258e` with the `piac` release `0.1.0+862`, one run of each step, one module at a time with `--jobs=6`:

| Build | `run.c`, `cc -O3 -ffast-math` | `stories`, clean | `stories`, proofs cached |
| --- | ---: | ---: | ---: |
| Total | 0.36 s | 437 s | 180 s |
| Proving (Z3) | | 257 s | 0 s |
| Encoding goals for Z3 | | 133 s | 133 s |
| Front end | | 6 s | 6 s |
| Code generation, each module | | 21 s | 21 s |
| `piac --link -O3`, and the C harness | | 20 s | 20 s |

The compiler is Apple clang 21.0.0 on macOS 27.0.1; `tools/bench/build_times.py --only stories` measures it, and [build-times.md](build-times.md) explains each column and has the other demos. A rebuild after an edit proves only the goals whose query changed, so most of a rebuild is encoding: `piac` still encodes every goal to look it up in the cache (ADR 0032), on one thread when these numbers were taken and on `--jobs` threads since. That, not Z3, is now the largest cost in a rebuild, and the next thing to make faster. A clean build is mostly two modules: `Pia.Format.Safetensors` takes 144 s, 132 of them in Z3, and `Pia.Llm.Llama` takes 76 s. Bazel builds a module as soon as the interfaces it imports exist, so on a machine with enough cores a clean build takes about as long as Safetensors. The Lean proofs of `exp` and `sin`, checked once by Bazel and kept as receipts, are not counted.

## How we got there

These are the M3 rounds, in order. Each cell is Pia's rate over `run.c`'s, best and, from round 5, median in brackets. The early rounds took the best of five runs, with no median.

| Round | Commit | What changed since the last round | stories260K | stories15M |
| --- | --- | --- | --- | --- |
| 0 | `f340d82b` | The starting point. | 0.53 | 0.71 |
| 1 | `73df4637`, `bd89d24a` | -O3 by default; MLIR folding and unrolling before LLVM; the program linked and optimised as one unit; a value cache laid out by coordinate; one `1/sqrt` a head; the timer over `run.c`'s span. | 0.73 | 0.82 |
| 2 to 4 | up to `1de58188` | A stronger inlining threshold in the linked unit, and the LLVM pipeline run through `PassBuilder` with its tuning options set. | 0.67 to 0.82 | 0.87 to 0.99 |
| 5 | `05bdbc86`, `c6983fda` | RoPE's angles once a layer, not once a head; the benchmark alternates runs and reports medians. | 0.70 (0.86) | 0.98 (1.00) |
| 6 | `d1a977cd` | Softmax's maximum as four independent chains. | 0.69 (0.96) | 0.97 (0.95) |
| 7 | `1ce9ce06` | Attention scores column by column, over a key cache laid out by coordinate. | 0.97 (0.95) | 0.98 (0.96) |
| 8 | `c47c90f6` | `exp` scales by 2⁻ⁿ with one multiplication; `noalias`, `nsw` and `nuw` from proofs (#647, merged from main). | 0.93 (1.29) | 1.01 (1.01) |
| 9 | `6c57ca2f` | One run instead of two, the checkpoint mapped, a hash index for the tokenizer, the weights in one prefaulted block (startup, see [End to end](#end-to-end)). A busy machine: `run.c` ran faster than in round 8, Pia the same. | 1.01 (1.27) | 0.97 (0.95) |
| 10 | `fbcda0b6`, `cce9ba00` | SwiGLU, the weight checks and `argmax` vectorised or tightened; the weights used in place. | 1.30 (1.38) | 0.98 (0.98) |

Rounds 2 to 4 measured the same work at three points while it was in progress, so their range is given, not each step. Round 4, at `1de58188`, reached 0.99 on stories15M.

### Round 1: the program as one unit

A callgrind profile at round 0, on stories260K, counted 429 million instructions for Pia against 276 million for `run.c`. The hot loop was not the problem: Pia's dot product already compiled to the same four-accumulator FMA loop that clang gives `run.c`. The extra instructions were at the boundaries between modules. `exp` took 28% of the time, at about 75 instructions a call, because it sat in another module and could not inline into softmax and vectorise there. Attention called `dot` 1.4 million times on 8-wide rows, where the call cost more than the work. And matvec called `dot` once per row, across a module boundary.

So `piac` now optimises a program as one unit, cross-module LTO done inside `piac`. Each Pia module compiles to LLVM bitcode (`piac --bitcode`), `piac --link` links the program's modules into one module, and LLVM optimises that at -O3 before code generation (`pia_link` in Bazel). This is step 6 of ADR 0076, which Dean had approved. The proofs do not change, since each module was proved against its imports' contracts before it was linked. -O3 is the default. Before LLVM, MLIR canonicalises, propagates constants (SCCP), eliminates common subexpressions, hoists loop invariants and fully unrolls small loops of known trip count (`optimiseBeforeLLVM`, skipped at -O0). [codegen.md](codegen.md) describes the pipeline.

The value cache moved to a coordinate-major layout, so the weighted sum over timesteps reads contiguous memory. And attention scales its scores by one `1/sqrt(head_size)` a head, not a division per score.

### Rounds 2 to 4: inlining

LLVM's default inlining threshold left the per-row `dot` and some small helpers as calls in the linked unit. `piac` now runs the LLVM pipeline through `PassBuilder` with `PipelineTuningOptions` and an inline threshold of 1000. After that, almost all of the `forward` pass is one function in both programs, as it is in `run.c`. On stories15M, matrix-vector products are 93% of `run.c`'s instructions, and there Pia's inner loop matches clang's instruction for instruction. That is why stories15M got to 0.99 here, and stayed near 1.0 from then on.

### Round 5: RoPE once a layer

`run.c` computes RoPE's frequency, cosine and sine for every pair of every head at every position: a `powf`, a `cosf` and a `sinf` for each. The angle depends only on the position and the pair's index within a head, so `rope_t` in `Pia.Float.Attention` computes each angle's cosine and sine once a layer and applies them to every head. Its bounds are proved, like the per-head version's.

### Round 6: softmax's maximum in four chains

Softmax first finds its input's maximum. Written as one running maximum, each comparison waits for the last, so the loop runs at the latency of a compare and select. `max_index` in `Pia.Float.Nn` keeps four running maxima over interleaved lanes and combines them at the end, so the four chains overlap. Its invariant says the result is a maximum of the lanes seen so far, and it needs the input to be finite, which softmax's contract already says.

### Round 7: attention scores by column

stories260K's heads are 8 wide. `run.c` computes each score as an 8-element dot product of the query with one timestep's key, and the compiler cannot do much with 8 elements. `head_scores` in `Pia.Float.Attention` turns the loop around. The key cache is laid out by coordinate, so one coordinate of every timestep is contiguous, and the scores are built as one `axpy` per coordinate: `scores[t] += q[c] * key[c][t]` over all timesteps `t`. That inner loop is as long as the sequence and vectorises fully.

The proof needed care. Each pass adds at most `1.02 p + 2` to every score's bound, where `p` is the product of the query's and the keys' bounds. The loop invariant carries `real c * b` after `c` coordinates, and two small lemmas move it from `c` to `c + 1`: one over machine integers (`real_succ`) and one over reals only (`acc_succ`).

### Round 8: exp in one multiplication

`exp` reduces `x` by `n ln 2`, evaluates a degree-7 polynomial in f64, and scales the result by 2⁻ⁿ. It used to scale by one multiplication per bit of `n`, eight dependent multiplications, because the verifier could not prove the value of a float built from its bits. After round 7, `exp` was about 20% of stories260K's time. Issue #650 fixed the verifier: `from_bits u` with a zero fraction and a normal exponent is now known to be exactly the power of two it encodes. `pow2neg` builds 2⁻ⁿ as the f64 whose exponent field is `1023 - n`, and `scale` multiplies once. The proof of `Pia.Float.Exp` went from 7.9 s to 2.4 s, and [verifier.md](verifier.md#floats-as-reals) has the details.

The same merge brought in #647 from main: `noalias` on buffer arguments that every call proves are apart, and `nsw` and `nuw` on additions, subtractions, multiplications and shifts proved not to overflow. Together they lifted stories260K's median from 0.95 to 1.29 and stories15M's to 1.01. The two changes reached the M3 together, so this round does not split the gain between them.

One more change in this round makes proofs faster, not the program. The proof benchmark had flagged `Pia.Float.Attention` 185% costlier after round 7. Most of that was one lemma, and the cause was in the verifier: every query declared every spec function of each theory the module imported, used or not, and one unused symbol of sort `Real` made Z3 treat a bit-vector goal as a goal over reals. `real (c + 1) = real c + 1.0` on a `usize` cost 33.7 million rlimit units in Attention and 3 thousand on its own. Queries now declare only the symbols they use. Attention's proof cost fell from 66 million to 32 million and `Pia.Float.Nn`'s from 92 million to 55 million.

## End to end

Dean asked for the gate to hold for the whole run as well as for the rate: a rate that leaves out a slow start would flatter Pia. So `bench_stories.sh` now also times each process from start to exit. It uses a small C helper that reads `CLOCK_MONOTONIC` before `fork` and after `waitpid`. The runs alternate and report best and median, as the rates do.

Before this work, a two-token stories15M run took 98 ms in `stories` and 24 to 29 ms in `run.c` on the Xeon. callgrind and the kernel's user and system times showed where the time went:

| Cost | Before | Fix | After |
| --- | --- | --- | --- |
| The weights loaded twice, by the one-step run and the timed run | 2 loads | One run. `stories` calls `stories_tick` after each token, and the rate starts at the first. | 1 load |
| The checkpoint copied into a buffer with `fread` | 60 MB copied | The file is mapped (`mmap`, with `MAP_POPULATE` on Linux), not read. | no copy |
| A second copy of the embeddings as the classifier, when the model shares them | 37 MB on stories15M | `stories` passes the embeddings as the classifier. | no copy |
| The tokenizer's `encode` scanned all 32,000 pieces for each lookup | 58M instructions | A hash index of the pieces, built once. `find` checks each candidate byte by byte, so its result is still proved. | 4M instructions |
| Copying 60 MB of weights into `calloc`'d memory faulted in one 4 KiB page at a time | 25 to 43 ms of system time | The weights share one 2 MiB-aligned block, prefaulted and on huge pages where Linux allows. | 4 to 13 ms |

After these fixes, a two-token stories15M run took 28 ms in `stories` and 23 ms in `run.c` on the Xeon. Counted in instructions, Pia's startup was already smaller than `run.c`'s, 75M against 116M, mostly because `run.c` sorts the vocabulary to encode the prompt.

The M3 still showed stories15M at 0.93 end to end, 19 ms longer than `run.c`. A Time Profiler trace of 30 runs of each program found that both spend 80 to 87% of their time in the same matrix-vector loop. Pia's extra time was in four places, and the next two rounds removed or shrank each one:

| Cost on the M3 | Fix | Commit |
| --- | --- | --- |
| Checking the weights as they load, 4.2% of Pia's run against `run.c`'s 1.5% for reading its file | The decode loops store every weight and fold the range check into a flag, with no branch, so they vectorise: 37M instructions down to 15M on the Xeon. | `fbcda0b6` |
| SwiGLU, 2.2%: `sigmoid` branched to one of two `exp`s, so the loop stayed scalar | `sigmoid` takes one `exp` of `-|x|` and selects, so SwiGLU vectorises. | `fbcda0b6` |
| Greedy sampling, 2.5% against 1.5% | `argmax` keeps the best value beside its index, as `run.c` does, rather than reloading it. | `fbcda0b6` |
| Copying 60 MB of weights out of the checkpoint | The weights are used in place in the mapped file, as `run.c` uses its own. `Pia.Llm.Llama.weight_offsets` finds where each weight's floats start and that each stacked weight's layers lie one after another, and `check_weights` proves the same bound `load_weights` does without the copy. `stories` copies as before when a file is not laid out that way. | `cce9ba00` |

The Metal warm-up thread that a GPU-capable build starts at load costs under 1 ms on stories260K and nothing measurable on stories15M (`PIA_GPU_WARM=0` to switch it off).

End to end, 256 steps, ms from process start to exit, best (median), on the M3 at commit `cce9ba00` with `--runs 5`, the same text on both models:

| Model | `run.c` -O3 -ffast-math | Pia, CPU | `run.c`/Pia |
| --- | --- | --- | --- |
| stories260K | 15.9 (16.2) | 14.3 (14.6) | 1.11 (1.11) |
| stories15M | 267.7 (272.2) | 274.1 (279.0) | 0.98 (0.98) |

The rates in the same round were 1.30 (1.38) on stories260K and 0.98 (0.98) on stories15M. Both models are within 3% of `run.c` end to end and by rate, which is the gate. Before these two rounds, at `6c57ca2f`, stories15M was at 0.93 end to end and 0.95 by rate.

Four rows at a time, sharing each load of `x`, made `run.c` slower on the M3 (0.93 of its median in 15 paired runs), so the products stay one row at a time.

## Where the differences come from

These are callgrind profiles of the two programs at round 8, on the Xeon, over a whole 256-step run, loading included. The instruction counts are not comparable across programs on x86, because of the vector widths above, but where each one spends its time is.

**stories15M is matrix-vector products.** 93% of `run.c`'s instructions are the inner loop of `matmul`. Pia's `matvec` compiles to the same loop on the M3, four 4-lane FMA accumulators over the row, so the two run at the same speed: 1.01 by best and by median. Attention, softmax and RoPE are each under 1% of `run.c`'s time at this size, so improving them hardly moves this ratio.

**stories260K is everything around the products.** At 64 wide, `run.c`'s matrix-vector products are only 48% of its instructions. Attention's two 8-wide loops, the score dot product and the weighted sum, take 27%, and `exp` takes 7% on Linux, where glibc's `libmvec` gives `run.c` a 4-lane `expf`. Pia is faster at every step of that remainder:

- **Scores:** Pia's scores are one long vectorised loop per coordinate, where `run.c` has an 8-wide dot product per timestep (round 7).
- **RoPE:** Pia computes the angles once a layer, where `run.c` computes them once a head with `powf`, `cosf` and `sinf` (round 5).
- **exp:** Pia's `exp` inlines into softmax and vectorises with it. It costs one polynomial and one multiplication, where `run.c` calls `expf` once per element. macOS has no `libmvec`, so on the M3 that call is a scalar one.
- **Softmax's maximum:** four overlapping chains in Pia, one in `run.c` (round 6).

That is how Pia's median is 1.29 of `run.c`'s on stories260K while the products alone run at the same speed.

**What Pia still pays for.**

- **Startup:** Pia checks every tensor's shape, that every weight is finite, and that `|w| <= 100.0`, where `run.c` checks nothing. Since the fixes in [End to end](#end-to-end) both use the mapped file in place, and the check is one vectorised pass over it.
- **Softmax:** softmax finds the maximum's index, not just its value, because its proof uses the index.

None of these touches the per-token rate enough to show at the 3% gate.

**What we did not do.** No change uses fast-math flags beyond the `@fp` licences the kernels already had. `-ffast-math` lets clang assume `run.c` never sees a NaN or an infinity, and reorder any float operation. Pia's kernels only reassociate the sums and fuse the products their licences name, and they prove finiteness instead of assuming it. MLIR vectorisation, a per-target cost model, and the GPU path for a whole token are work for a later release (ADR 0080).

## The forward pass on Pia.Linalg

Since 0.1.0 (issue #672), `forward` is written with the ops of `Pia.Linalg.Float` (`matvec`, `rmsnorm`, `swiglu`, `accumulate`, `rope`, `store_column` and `attention`) in place of the wrappers `Pia.Llm.Llama` kept around each kernel. Each op calls the same proved kernel as before, so the code each token runs is the same, and the 3% gate is measured again on the M3 with `tools/llm/bench_stories.sh`.

Every pull request now also counts the engine's instructions on Linux. `bench/codegen/llama` generates 256 tokens greedily on a model of stories260K's shape whose weights are made in memory, with the Pia engine and with `run.c`'s forward pass, which must print the same tokens. It is built with the codegen benchmark's flags, `-O3` without `-ffast-math`, so `run.c`'s sums are not vectorised there, as they are in the gate's build; read the count as Pia's own trend from change to change, not as the gate's ratio. [How the compiler is measured](performance.md) lists it with the other checks.
