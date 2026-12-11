# 129. A catalogue of reusable theories, each shipped with the Pia code that refines it: theories take theories as parameters, theory-building metaprograms stay first-class, and least relations are inductive

Date: 2026-12-11

Status: Accepted (2026-12-11, with Dean's answers below). Extends [ADR 0036](0036-library-theories.md), [ADR 0088](0088-theories-cross-module-boundaries.md) and [ADR 0102](0102-theories-and-models-are-checked-not-trusted.md). The design was reviewed as a visual document first: [A catalogue of reusable theories](https://claude.ai/artifact/Wycod6EeBU7wUWPmj8s4Vv), which holds the diagrams and the worked examples this ADR cites.

Priority (Dean, 2026-12-11): parked for the next minor release, behind the release being cut now. Its issues are labelled `release: next`.

## Context

Dean proposed (2026-12-10) a catalogue of theories, each proved in isolation and published as a library, that user code reuses and composes as a vocabulary for requirements: automata, graphs, orders, type systems. He added two conditions the same night. The catalogue stays tied to people writing software in Pia, "not just purely theoretical pursuit (unlike Lean or TLA and other academic leaning tools)". And it is where Pia centralises and publicises the optimisations that published results allow, so that when the state of the art moves, every library built on a theory benefits: the four colour theorem lets a colouring routine drop its failure path, and the `Graph` entry should ship a Pia-native graph library in the style of Boost.Graph.

Most of the machinery exists: theories with sealed models (ADR 0036), theories exported across modules with `@modelled` status and generated instances named after their arguments (ADR 0088), models checked rather than trusted (ADR 0102), laws run against foreign code (ADR 0093), and theory-building metaprograms such as the prelude's `machine`. [docs/theories.md](../theories.md) already holds a dozen theories. The roadmap names "a growing catalogue of theories" after the 1.0 bar.

Two pieces are missing. Both were found with the prebuilt piac from `main` on 2026-12-09, and the design document shows the runs:

1. **Two theories cannot share a sort.** A theory `Sched` whose `rank` returns `Order.t` cannot be modelled: the model's `rank` returns `u8`, and piac reports `expected Order.t, found u8`, since nothing says which model of `Order` the model of `Sched` sits on.
2. **Closure axioms cannot say "least".** A `Graph` theory whose reachability contains the edges and is reflexive and transitive proves "two hops reach". It cannot prove that a node with no outgoing edge reaches only itself, because a model in which every node reaches every other one meets the same axioms, and ADR 0102's checks accept that model. Most safety requirements ("no cycle", "no path from input to the database", "never shipped unpaid") have this shape.

## Decision

### 1. An entry is a theory and the Pia code that refines it

The catalogue lives in `lib/Pia/Theory/`, one module per entry, beside the library code that refines it (Dean, 2026-12-11). An entry joins the catalogue only when it has all of these:

- a theory exported `@modelled`: every axiom proved by a model in Pia, or by a pinned Lean model (ADR 0061);
- **running Pia code that refines it**: a library whose types link to the theory's sorts through sealed `view` functions (ADR 0088, section 4), proved against the axioms;
- a runnable example of a requirement written in the theory and proved of that code;
- a benchmark of the refining code in `tools/bench`, doing the same work as the C, C++ or Rust it is compared with, with build times beside run times;
- a lemma library proved once from the axioms, and a page in the public docs that lists the lemmas and the results it carries (section 5).

A theory with no Pia code that uses it does not enter, however well it is proved.

### 2. Theories take theories as parameters (Dean, 2026-12-09)

A theory may be a function of other theories, as a type may be a function of types:

```ocaml
let theory Sched = let (O : Order) => sig
  let sort task
  let spec rank : (x : task) -> O.t
  let spec before : (x : task) -> (y : task) -> bool
  let axiom ranked (x : task) (y : task) @trigger(before x y)
    requires before x y ensures O.below (rank x) (rank y)
end

let model sched_m : Sched nat_order = struct
  let sort task = u8
  let spec rank (x : u8) : u8 = x
  let spec before (x : u8) (y : u8) : bool = x <= y
end
```

- **A model names the models it sits on.** `sched_m : Sched nat_order` says that `O.t` is `nat_order`'s carrier, `u8`, so the model above checks. Its obligations are proved with `nat_order`'s definitions in scope.
- **Clients prove against every instance.** A lemma that takes `(O : Order)` sees `O`'s axioms and never a model of `O`, so it is proved once and holds for every order. This is the layering CLAUDE.md asks for when proofs grow: each layer is proved once against the layer below, and upper goals stay small.
- **Instances are canonical.** `Sched<O>` is named after its arguments, as ADR 0088's generated instances are, so the same instance built in two modules has one set of items and SMT symbols, and proofs combine.
- **Sharing is naming the same argument.** `Reach (Graph O.t)` and `Sched O` share `O.t` because both are applied to `O`. There is no separate sharing clause, and two different orders on the same carrier stay distinct.

### 3. Theory-building metaprograms stay first-class (Dean, 2026-12-10)

Parameters do not replace metaprograms that build theories, and nothing here restricts them. Some theories are best generated from data: a state table (`machine`), a table of typing rules, a lane type and width (`lanes_theory t k`). The two combine:

- A metaprogram may take theories as arguments and may return a parameterised theory. `Automata.product a b` builds the joint theory of two generated machines.
- A generated instance is canonical whether its arguments are values, types or theories, so a theory a metaprogram builds and one written with parameters share sorts when they name the same arguments.
- Parameters fit a lemma that must hold for every instance. A metaprogram fits a theory whose shape comes from data, or one where a goal per table row keeps the proofs free of quantifiers.

### 4. Least relations are inductive, and "never" is proved by an invariant (Dean, 2026-12-09)

A theory declares a least relation with `let inductive`:

```ocaml
let inductive reach : (a : node) -> (b : node) -> bool =
  | here : reach a a
  | step (x : node) : edge a x -> reach x b -> reach a b
```

- **What it builds.** One axiom per case, the closure facts clients use today, and an induction principle that the verifier instantiates for a goal that asks for it.
- **What a model must do.** Define the relation by recursion with a `decreases` measure, which makes it the least relation meeting the cases. The induction principle is second order, so it is checked through that measure, or in Lean. The model in which every node reaches every node has no such definition and is rejected.
- **"Never" by invariant.** To prove that `b` is not reachable from `a`, give a set `S` holding `a`, closed under `edge`, and not holding `b`. Each of those is a goal free of quantifiers. For a concrete graph an engine finds `S`, the set a breadth-first search visits; for a symbolic one the author writes it, as a loop invariant is written today.
- **Certificates.** An entry may bring an untrusted engine for its own goals, such as product construction for automata or a search for graphs. Its answer is a certificate checked by the proved checker of [ADR 0122](0122-a-prover-in-pia-is-a-ladder-of-engines-behind-one-proved-checker.md). An answer without one is reported as the engine's claim, never as checked.

`inductive` is a new keyword. The step that adds it adds a migration rule for programs that use it as a name (ADR 0073).

### 5. Published results become library optimisations (Dean, 2026-12-10)

An entry is also where Pia keeps the published results its libraries rely on. Each one is a lemma of the entry with its provenance, it appears in `--trust-report`, and the entry's docs page lists what it lets code do. When a result improves, the entry changes once, and every library that refines it picks the change up on its next proof.

- **A result proved in Pia or in Lean** is an ordinary lemma.
- **A result proved only elsewhere** is trusted, with the proof it cites, until it is ported, and code that relies on it imports the entry `trusting`. The four colour theorem is the first example: it covers planar graphs, and its formal proof is in Coq (Gonthier); it was not in Mathlib when this was written.
- **An answer that is its own certificate needs no trust when the program runs.** A colouring, a cut or a topological order is cheap to check, so the routine returns it and the check proves it. The theorem's value is before the run, for sizing storage (two bits a colour) and dropping a failure path.

### 6. The first cut is Order, Graph and Automata (Dean, 2026-12-11)

Each first entry exercises one missing piece, and each already has Pia code to refine it:

| Entry | What it exercises | Pia code that refines it |
| --- | --- | --- |
| `Order` | theory parameters | the B+ tree and red-black maps' comparators, `sort` |
| `Graph` | inductive relations, invariant certificates, published results | `Pia.Graph` (below), `spread` task graphs, layer pipelines ([ADR 0091](0091-models-as-pipelines-of-layers-over-tile-theories.md)) |
| `Automata` | products, engines, metaprograms over theories | socket `Conn` states, HTTP/2 stream states, an order workflow example |

**`Pia.Graph`** is a graph library written in Pia in the style of Boost.Graph: its concepts (incidence, adjacency and vertex-list graphs) as Pia concepts refining `Graph` through `view`, so an algorithm proved once serves every storage; adjacency lists and compressed sparse rows that take their allocator once, at construction; breadth-first and depth-first search with visitors as lambdas, whose visited set is the certificate of section 4; algorithms that return certificates where one exists (a path, a topological order, a cut, a colouring); and a benchmark against Boost.Graph doing the same work.

A `Types` entry, for the soundness of a table of typing rules, follows once models can hold recursive types.

## Checklist ([README](README.md#before-you-propose-an-adr))

- **Strongest guarantee by default.** Entries enter `@modelled`. A result proved only outside Pia is trusted, listed in the trust report, and needs `trusting`. An engine's answer counts as checked only through the proved checker.
- **No version numbers.** The work is `release: next`, the next minor release, behind the release being cut now.
- **Deferred steps.** The `Types` entry waits on recursive types in models; nothing ships under its name meanwhile. Engines (step 5) wait on ADR 0122's checker; until then an entry's goals go to the ladder and Z3 as today, and nothing claims to be checked. No shipped abstraction is weaker than its name.
- **No workarounds in public APIs.** Composition is a language feature, not a convention of passing strings to metaprograms. `Pia.Graph`'s containers take their allocator once.
- **Like-for-like benchmarks.** `Pia.Graph`'s benchmark frees what it allocates, does not presize, and reports build times.

## Consequences

- Requirements can be written in a shared, proved vocabulary, and the code that meets them is proved against it.
- Layered theories give the verifier smaller goals: a client of `Sched O` never sees a model of `O`.
- Safety requirements ("never") become provable, with certificates that are cheap to check.
- Every entry costs a library, an example and a benchmark, so the catalogue grows only as fast as Pia code needs it.
- `inductive` is a new keyword, with a migration rule.

### Implementation order

Each step is one PR with tests, docs and skill changes. Steps 1 and 2 are independent.

1. **Theory parameters** (section 2) (M): parameterised theories, models that name their argument models, canonical instances with theory arguments, metaprograms that take and return them (section 3). Done when the design document's example 3 proves.
2. **Inductive relations** (section 4) (M): `let inductive`, models by measure, invariant certificates, the migration rule. Done when the model in which everything reaches everything is rejected and the sink lemma proves.
3. **First cut** (section 6) (M each): `Pia.Theory.Order`, `Pia.Theory.Graph` with `Pia.Graph`, and `Pia.Theory.Automata`, each with its refining code, example, benchmark and docs page.
4. **Results with provenance** (section 5) (S): provenance on trusted results in the trust report and the entry's docs page.
5. **Entry engines** (section 4) (M/L): automata products and graph search, with certificates, after ADR 0122's checker.
6. **`Types`** (L): after recursive types in models.

## Answers to the open questions

- **How theories compose** (Dean, 2026-12-09, decision card): theories take theories as parameters, over sharing clauses or metaprograms alone.
- **Metaprograms** (Dean, 2026-12-10): theory-building metaprograms and their combinations are not disallowed; where they are the better way, they are used.
- **How "least" is said** (Dean, 2026-12-09, decision card): `let inductive`, models by measure, invariant certificates for "never", over sending every such proof to Lean or allowing only finite carriers.
- **Where it lives and what comes first** (Dean, 2026-12-11): `lib/Pia/Theory/`, first cut `Order`, `Graph` and `Automata`, each shipped with Pia code that refines it; parked for the next minor release, `release: next`.
