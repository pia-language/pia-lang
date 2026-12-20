# 134. Graph computations are Pregel vertex programs, lowered to proved semiring kernels over fixed-width rows, pulled by default, run on threads, SIMD lanes and the GPU

Date: 2026-12-20

Status: Accepted (2026-12-20, Dean). Tracking [#1619](https://github.com/pia-language/pia-lang/issues/1619). The design was reviewed first as a visual document, [Pregel-style graphs in Pia](https://claude.ai/artifact/EagtGWbnXPTXMPd9Qc1ivy). Dean chose on decision cards (2026-12-20): the surface (Pregel vertex programs lowered to semiring kernels), pull as the default, where the billion-vertex runs happen (the iMac in memory, then streamed rows), and SQL/PGQ graph queries in the data milestone. Milestone: data (`release: later`, `theme: data`). It builds on `Pia.Graph` and `Pia.Theory.Graph` ([ADR 0129](0129-a-catalogue-of-reusable-theories.md), section 6), which come first.

## Context

Dean (2026-12-20) asked for concurrent, SIMD and GPU graph traversal and computation in Pia, using the ideas of Pregel (vertex programs in bulk-synchronous supersteps) and its successors. He added a conjecture: for graphs whose adjacency counts are fixed or well bounded, SIMD comparisons and GPU traversal kernels could scale to millions and billions of vertices and edges.

Pia already has most of the machinery:

- `spread` with per-iteration ownership ([ADR 0060](0060-spread-v0-ownership-and-runtime.md)) and collectives as barriers ([ADR 0086](0086-spread-collectives.md)), with shared loop invariants ([ADR 0089](0089-shared-loop-invariants.md)). [`pull_spread.pia.md`](../pull_spread.pia.md) is already a Pregel program over a degree-8 grid graph, proved equal to its sequential step.
- `simd t k` with lane contracts ([ADR 0087](0087-simd-vectors-as-a-library-type.md)).
- `@place(gpu)` spreads and placed sequences on Metal, with zero-copy buffers in unified memory and a measured device float model ([ADR 0068](0068-gpu-compute-through-spirv-and-metal.md)).
- Atomics with checked orders ([ADR 0052](0052-atomics.md)), cost bounds ([ADR 0062](0062-cost-bounds-in-contracts.md)), and `Monoid` in `Pia.Exec` ([ADR 0106](0106-senders-and-receivers.md)).

The design document turns the conjecture into three claims a measurement can break:

- **C1, balance.** With degree bounded by `k`, lanes and GPU threads stay equally busy as `n` grows.
- **C2, scale.** Edges per second stays flat from 2^20 to 2^30 vertices and beyond.
- **C3, proof cost.** A kernel's proof does not grow with `n`.

Bounded degree gives C1 directly. It does not give locality, though. At a billion vertices a frontier bitmap is 125 MB and a `u32` distance array 4 GB, so each neighbour read is either a 4-byte sequential load or a 128-byte DRAM miss, and vertex order decides which. The experiment therefore treats locality as its main variable and degree regularity as the second.

## Decision

### 1. Storage is `Pia.Graph`'s `csr`, made generic over where a row starts

There is one storage type, agreed with the `Pia.Graph` design. `csr` takes a `RowIndex` model. **Stored offsets** is ordinary compressed sparse rows. **Fixed `k`** is ELL: row `u` starts at `u * k`, there is no offsets buffer, short rows are padded with `u` itself, and an optional slice holds the true degree. **Sliced `c k`** is SELL-C: slot `j` of `c` consecutive vertices is contiguous, so it is one vector load. Each model proves the law `at_edge`, that `start u + j` is in bounds and the target names a vertex. Kernels use only that law, which keeps their goals free of `n`-sized terms.

Vertex ids are a distinct `u32` type. Offsets and edge positions are `usize`, because `n * k` passes 2^32 well before `n` does. Dense graphs use bitset blocks, a `Matrix` model of the adjacency concept, where a frontier step is a row AND followed by a test for any set bit. Frontiers are either a sparse list or a bitmap of 64-bit words.

### 2. The surface is a Pregel vertex program, lowered to semiring kernels

A program is a record: `state`, `message`, `combine`, `update` and `halt`. `Pia.Pregel` is a metaprogram that lowers it to one semiring step per superstep: a masked vector-times-matrix product over `(⊕, ⊗)`, such as `(min, +)`, `(or, and)` or `(+, ×)`, in `Pia.Graph.Semiring`. The semiring laws (associativity, identities, distributivity) are proved once, where each semiring is declared. A schedule is a kernel for the semiring step: scalar (the specification), `spread`, `simd`, or `@place(gpu)`. How a schedule is passed (a type argument, an attribute, or `|> execute` as in [ADR 0091](0091-models-as-pipelines-of-layers-over-tile-theories.md)) is settled when step 6 is built, under the no-workarounds rule.

In Pia's terms, a Pregel superstep is one iteration of a loop inside a `spread`, with `Pia.Par.exchange` as the barrier. A message is a read of a neighbour's published cell. The combiner is a `Monoid`. Vote to halt is a `Pia.Par.every` over "no change", and aggregators are the existing collectives.

### 3. Pull is the default; push and direction switching are opt-in

A pull kernel has each vertex read its neighbours' published cells and write only its own, so it is race free by `@owns` and deterministic. That is the strongest guarantee, so pull is the default ([ADR 0004](0004-strongest-guarantee-by-default.md)). Push, where frontier vertices write into their neighbours, is opt-in and needs a combiner that is an atomic (atomic min or or, [ADR 0052](0052-atomics.md)). Direction switching, as in Ligra and GAP (push while the frontier is small, pull once it is large), is opt-in too, and allowed only for semilattice combiners: for those, the order of writes cannot change the result, so the switch needs no new proof. Float sums stay pull, since their result depends on order.

### 4. What is proved

- **Bounds**: from `at_edge`, at each read.
- **Races**: by ownership for pull, and by atomics for push.
- **Termination**: a monotone state over a semilattice, with a `decreases` measure, proved once in the generic kernel.
- **The answer**: an invariant certificate, as [ADR 0129](0129-a-catalogue-of-reusable-theories.md) section 4 describes and Graph500 validates. For BFS: the source is at distance 0; every edge has `dist v <= dist u + 1`; every reached vertex other than the source has a neighbour one closer; every unreached vertex has no reached in-neighbour. Each clause is per vertex and owned by one iteration, so it is a shared loop invariant. `Pia.Graph`'s proved linear checker states the same certificate. An untrusted import or a streamed graph checks it at run time in one O(n·k) pass.
- **Cost**: `costs iterations <= steps * n * k`, which is exact for fixed-width rows.
- **Float programs** such as PageRank: error bounds from the SIMD lane contracts or the GPU device model, over a fixed number of steps.

### 5. Graph queries in the data milestone (SQL/PGQ)

Dean put SQL/PGQ property-graph queries into the data milestone (decision card, 2026-12-20). This amends [ADR 0082](0082-release-0-3-0-gates.md) and the [roadmap](../roadmap.md). A `GRAPH_TABLE` with `MATCH` patterns compiles to a vertex program run by these kernels. Its meaning in the relational algebra theory comes from `Pia.Theory.Graph`'s reach and path relations. The relational algebra theory gains a `GRAPH_TABLE` operator with that meaning ([#1604](https://github.com/pia-language/pia-lang/issues/1604), tracked under the SQL compiler's [#1609](https://github.com/pia-language/pia-lang/issues/1609)). Its access path to the graph kernels is a `Pia.Exec` sender, the same way queries are run.

### 6. The experiment that tests the conjecture

- **Graphs**: random `k`-regular graphs, the same graphs reordered (reverse Cuthill-McKee, Gorder), 2D and 3D grids and meshes, road networks, power-law graphs (R-MAT or Kronecker) as the control, and dense random blocks.
- **Sizes**: 2^20, 2^24, 2^28 and 2^30 vertices, plus 2^32 through streamed rows. Every graph comes from a seeded generator written in Pia.
- **Kernels**: BFS (pull, push and switching), connected components, PageRank in f32, then shortest paths by delta stepping.
- **Machine**: the iMac's M3, on the GPU and on CPU threads, in memory up to its RAM. Beyond that, fixed-width rows are streamed from disk (Dean, decision card, 2026-12-20).
- **Reported**: edges traversed per second, bytes per edge against the roofline model in the design document, lane utilisation, proof time per kernel, and build times as [build-times.md](../build-times.md) lays them out.
- **Baselines, like for like**: the GAP Benchmark Suite (BSD), SuiteSparse:GraphBLAS (Apache 2.0) and Ligra (MIT). Gunrock is CUDA only, so its published numbers are cited rather than run.
- **Verdict**: C2 holds for a graph family when throughput at the largest size is at least 70% of its throughput at 2^24 and within 2x of the roofline.

## Checklist (docs/adr/README.md)

- **Strongest guarantee by default.** Pull kernels are race free and deterministic by default, and every result is proved against its certificate. Push and direction switching are named opt-ins, and switching is allowed only where it provably cannot change the answer.
- **No version numbers.** The work is in the data milestone, `release: later`.
- **Deferred steps.** None leaves an abstraction weaker than its name. Each schedule ships proved, or it does not ship. Streamed rows are part of the plan, not deferred.
- **No workarounds in public APIs.** The schedule argument waits for the language's own way of passing it (section 2). `csr` takes its allocator once, at construction, as `Pia.Graph` does.
- **Like-for-like benchmarks.** Section 6: every side frees what it allocates, starts empty and is not presized, and build times are reported.

## Steps

All come after `Pia.Graph`'s `csr`, concepts and traversal (ADR 0129, section 6). Sizes are relative effort, not time.

1. **Probe** (M): fixed-width rows, seeded generators, scalar pull BFS and connected components proved, the GAP baseline and the roofline model. This answers C3 and gives C2's first points.
2. **Threads** (M): a spread over blocks of 64 rows, with bitmap frontiers. This needs a uniform early exit on a collective's result, `@owns` at the granularity of a 64-bit word, and a lemma shape that keeps `n * k` out of bit-blasting.
3. **GPU** (M): a placed pull step and placed supersteps, with a device-side stop test between batches of supersteps.
4. **SIMD** (M): SELL-C rows and dense bitset blocks, with `Pia.Simd` gaining `gather` and `any_nonzero` with lane contracts.
5. **Push and switching** (M): semilattice combiners on atomics, CPU then GPU, which needs atomics in placed spreads.
6. **The surface** (L): `Pia.Pregel` and `Pia.Graph.Semiring`, built once the kernels they generate have been measured.
7. **Beyond RAM** (L): fixed-width rows streamed from disk through `Pia.Sys.Pages`, double buffered, with the certificate checked per block.
8. **Graph queries** (L): SQL/PGQ `GRAPH_TABLE` lowered to vertex programs, in the SQL compiler.

## Consequences

- The data milestone grows by graph queries, and its demo answers some of them on the GPU.
- `Pia.Graph`'s `csr` carries a `RowIndex` parameter from the start, so fixed-width rows need no second storage type.
- The experiment may break the conjecture for random graphs at scale. That result is published like any other, with the numbers.
- Gunrock's load balancing for power-law graphs on the GPU is out of scope at first. Power-law graphs are the experiment's control, not its target.
