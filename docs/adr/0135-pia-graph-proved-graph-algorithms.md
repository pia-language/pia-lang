# 135. Pia.Graph: Boost.Graph's concepts as proved Pia concepts, opaque vertices lowered to dense indices, and the algorithms a front end in Pia needs first

Date: 2026-12-20

Status: Accepted (2026-12-20, Dean, with his answers to five decision cards). This ADR expands `Pia.Graph`, the `Graph` entry of [ADR 0129](0129-a-catalogue-of-reusable-theories.md), section 6. The design was reviewed first as a visual document: [Pia.Graph: proved graph algorithms for the standard library](https://claude.ai/artifact/1NFJ6WyV89iXH3KDJQr2wq), which holds the diagrams and worked examples this ADR cites. It shares its storage with [ADR 0134](0134-pregel-vertex-programs-over-semiring-kernels.md) (Pregel vertex programs over proved semiring kernels).

Priority: `release: next`, `theme: pia in pia`, behind the release being cut now, as ADR 0129 set it. Tracking [#1631](https://github.com/pia-language/pia-lang/issues/1631); steps [#1621](https://github.com/pia-language/pia-lang/issues/1621) to [#1630](https://github.com/pia-language/pia-lang/issues/1630).

## Context

Dean (2026-12-20): port Boost.Graph into a set of fundamental graph algorithms in the standard library, because a compiler written in Pia will need them. A front end is mostly graphs: imports, calls, type definitions, control flow, loans. Today the C++ front end does each graph walk by hand, and none of them is proved.

The design is clean room, written from Boost.Graph's public documentation and published algorithms (Boost is BSL-1.0). Nothing GPL is read or used.

Three things that Boost.Graph leaves to the programmer are what Pia can prove:

- **What an algorithm returns.** A topological order, a component labelling, a dominator tree. Boost documents them; Pia proves them against the concepts.
- **What a visitor may assume.** Boost's visitor events have documented preconditions that nothing checks.
- **That a graph does not change during a traversal.** Boost calls this undefined behaviour; Pia's loan checker rules it out.

## Decision

### 1. Concepts with laws, linked to `Theory.Graph`

Each Boost.Graph concept is a Pia concept (ADR 0034) whose laws link it to `Theory.Graph`'s `edge` through `view` (ADR 0088), so an algorithm is proved once against the theory and serves every storage.

| Boost.Graph | Pia concept | Laws |
| --- | --- | --- |
| VertexListGraph | `VertexList g` | every vertex is listed once |
| IncidenceGraph | `Incidence g`: `degree`, `target g u i` | each target is an edge, and every edge out of `u` has an index |
| BidirectionalGraph | `Bidirectional g` | the in-edges are exactly the reversed out-edges |
| AdjacencyGraph | `Adjacency g`: `out_edges g u` as a `View` (ADR 0105) | the view's entries are the targets in order |
| EdgeListGraph | `EdgeList g` | each edge is listed once |
| AdjacencyMatrix | `Matrix g` | `has_edge` decides `edge` |
| MutableGraph | `Growable g` | `add_vertex`, `add_edge` are fallible and add exactly one element |

Out-edges are by index, with a `View` on top for `for` loops and pipelines. A traversal borrows its graph.

### 2. Opaque vertices with a proved index, lowered to integers (Dean, 2026-12-20)

Algorithms see opaque vertices, as Boost.Graph's descriptors are. A proxy theory `Indexed` gives each storage's vertices a dense index: `index` and `at` are inverse bijections between vertices and `0 .. order`. A substitution lemma, proved once, says a property map read through a vertex equals a slice read at its index. Any storage whose model meets `Indexed` stands in for any other, and proofs never see an index.

A new MLIR pass on the `pia` dialect, before lowering to `memref`, devirtualises: where a model's `index` is the identity or an affine map, it rewrites the sort's values to integers, property-map `get` and `set` to loads and stores, and vertex equality and hashing to integer ops. A property map that would be a hash map keyed by vertex becomes a dense slice. The pass is sound because proofs used only the axioms and the model is proved to meet them (ADR 0102); it is the rewrite ADR 0078's `pia-lib-lower` makes for library ops, proved rather than trusted.

**The pass is general (Dean, decision card 2026-12-20).** It applies to any theory whose model is a proved bijection onto a dense index range. `Pia.Graph` is its first user; `Pia.Mem.Nodes` handles follow, then arena ids and map spots.

A storage with no cheap index (an adjacency list keyed by a B+ tree, or an implicit graph of record states) keeps its descriptors, and its property maps stay maps.

### 3. Storage

Every storage takes its allocator once, at construction, and frees what it holds on drop.

- `csr`: compressed sparse rows, generic over a `RowIndex` concept whose law `at_edge` proofs use, so they never depend on the vertex count. Models: stored `offsets` (default), `fixed k` (ELL: start `u * k`, no offsets, short rows padded with a self-loop, an optional true-degree slice) and `sliced c k` (SELL-C: slot j of `c` consecutive rows is one vector load). These models are agreed with ADR 0134.
- `bicsr`: a `csr` and its transpose, for `Bidirectional`.
- `adjacency`: a `vec` of `vec`s, for `Growable`.
- Implicit graphs: a record of lambdas computing `degree` and `target`.
- Dense bitset blocks: a model of `Matrix`.

Vertex ids in index-cheap storages are a distinct `u32` type; edge positions and offsets are `usize`, because `n * k` passes 2^32 long before `n` does. A distinct `u32` type already works in an `@place(gpu)` spread.

The `csr` invariant states the bound per row (`offsets.[u + 1] <= len targets` for every `u`), not "offsets rise and the last one fits": the two are equivalent only by induction, which Z3 cannot do (seen while writing the design document; the slow failure is reported on [#618](https://github.com/pia-language/pia-lang/issues/618)). The quantified facts sit behind opaque specs with exported lemmas, so clients' goals never see them.

### 4. Visitors are records of named events, built by `visit` (Dean, 2026-12-20)

Each algorithm declares its events once, each typed with the contract the algorithm promises at it (`tree_edge u w` requires `u` seen, `edge u w` and `w` unseen). A metaprogram generates the visitor record type from that table. A second metaprogram, `visit`, takes a record literal naming only the events a caller uses, rejects a name that is not an event, and fills the rest with no-ops:

```ocaml
let v = visit bfs_visitor {
  tree_edge = (let [inout parent] (u : vertex) (w : vertex) => parent.[w] <- u)
} in
bfs g s v
```

Each event is passed by name, so two lambdas cannot be swapped by mistake. A no-op is inlined away and costs 0 calls, so the algorithm's `costs` bound holds with or without a visitor. Named and defaulted arguments in the language get their own design document later; if they land, `visit` becomes a thin alias and call sites keep their shape.

### 5. Algorithms, proved, with cost bounds

The first cut is what a front end in Pia and `coal` call:

| Algorithm | Proved | Cost bound |
| --- | --- | --- |
| Breadth-first search | visits exactly the vertices `reach`es from the source; hop distances | iterations <= V + E |
| Depth-first search, iterative | parenthesis theorem; a back edge exists iff there is a cycle | iterations <= V + E |
| Topological sort | an order with every edge forward, or a cycle of real edges | iterations <= V + E |
| Strongly connected components (Tarjan or Pearce) | same id iff mutually reachable; ids in reverse topological order | iterations <= V + E |
| Union-find, union by rank, path halving | classes are the equivalence closure of the unions | each op <= `bits n`; the inverse-Ackermann bound is advisory (ADR 0121) |
| Dominator tree, Lengauer-Tarjan (Dean, 2026-12-20) | `idom v` dominates `v`, and every dominator of `v` dominates `idom v` | iterations <= (V + E) x `bits V`; the near-linear bound of the balanced version is advisory |
| Monotone dataflow worklist | the least fixpoint over a lattice from `Theory.Order` | iterations <= height x E |

The second cut follows: Dijkstra, Bellman-Ford, Kruskal, greedy colouring (with the four colour theorem as a trusted result with provenance, ADR 0129 section 5) and push-relabel maximum flow.

The default is the strongest guarantee: each algorithm is proved, with no failure path and no runtime check. Where a certificate is cheap (an order, a cycle, a colouring, a shortest-path tree, a cut), the algorithm also returns it, with a proved linear checker, so a result can cross a boundary and be checked again there. That includes a parallel or GPU engine's result, which ADR 0134 checks with the same BFS checker. That checker also states its clause in pull form: every unvisited vertex has no visited in-neighbour.

### 6. "Cannot reach" needs `let inductive` first (Dean, 2026-12-20)

Without a least `reach`, BFS could prove what it reaches and never what it cannot. ADR 0129 step 2 (`let inductive`, models by measure, invariant certificates) therefore lands before any traversal ships. `Theory.Graph` then proves `closed_set_unreachable` once by induction, and BFS's visited set is its certificate. Concepts and storage are built alongside step 2.

### 7. Benchmark against Boost.Graph

`csr` against `compressed_sparse_row_graph` and `adjacency` against `adjacency_list<vecS, vecS, directedS>`, running BFS, DFS, topological sort, SCC and (second cut) Dijkstra. The graphs are R-MAT graphs from the Graph500 generator (scales 16 to 24), 2D grids, and Pia's own import and call graphs. Both sides build from the same unsorted edge list, free what they allocate and do not presize. Results report construction time, algorithm time, peak memory and build times (ADR 0032 amendment), and get a row in `docs/build-times.md`.

## Checklist ([README](README.md#before-you-propose-an-adr))

- **Strongest guarantee by default.** Every algorithm is proved; certificates are extra. Parallel engines are opt-in and checked. The sharper union-find and dominator bounds are advisory and say so.
- **No version numbers.** `release: next`, behind the release being cut now.
- **Deferred steps.** No traversal ships before `let inductive` (section 6), so none is weaker than its name. The second cut follows the first; nothing in the first cut depends on it. Named arguments are a later design; `visit` gives the same call-site shape now. Nothing shipped is weaker than its name.
- **No workarounds in public APIs.** Containers take their allocator once. Visitors are a generated record type, not a convention. Devirtualisation is a compiler pass over a proved theory, not a second API.
- **Like-for-like benchmarks.** Section 7.

## Consequences

- The self-hosted front end and `coal` get proved import ordering, recursion groups, dominators, dataflow and union-find.
- The devirtualisation pass gives every opaque handle with a proved index the code of a raw integer, starting with graphs.
- `Pia.Graph` and ADR 0134's Pregel engine share one storage, one frontier step and one checker.
- `inductive` arrives as a keyword through ADR 0129 step 2, with its migration rule.

### Implementation order

Each step is one PR with tests, the skill pack and the public docs.

1. **`let inductive` and `Theory.Graph`** (M): ADR 0129 step 2, then `edge`, `reach`, the sink lemma and `closed_set_unreachable`.
2. **`Indexed` and the devirtualisation pass** (M/L): the proxy theory, the substitution lemma, the `pia`-dialect pass, `csr`'s model as the first user.
3. **Concepts and static storage** (M): section 1's concepts, `csr` with its `RowIndex` models, `bicsr`, implicit graphs.
4. **Visitors** (S): the event-table metaprogram and `visit`.
5. **Traversal** (M): BFS, iterative DFS, topological sort, the checkers, and the public frontier step shared with ADR 0134.
6. **The compiler's algorithms** (M/L): SCC, union-find, Lengauer-Tarjan dominators, the dataflow worklist.
7. **Growable storage** (S): `adjacency`.
8. **Benchmark and docs** (M): section 7, `docs/library.md` rows, a literate showcase page that finds a call graph's recursion groups.
9. **Second cut** (L).
10. **`Pia.Mem.Nodes` handles through the pass** (M).

## Answers to the open questions (Dean, 2026-12-20, decision cards unless noted)

- **`let inductive` first:** yes; no traversal ships before it.
- **Vertex ids** (Dean, in the thread): opaque vertices with an `Indexed` proxy theory, devirtualised by the compiler, rather than either dense ids or Boost-style descriptors alone.
- **Dominators:** Lengauer-Tarjan first, over the recommended Cooper-Harvey-Kennedy.
- **Visitors:** the `visit` metaprogram now; named arguments are a separate, later design.
- **Scope of the devirtualisation pass:** general, for every theory whose model is a proved bijection onto a dense index range, with graphs first.
