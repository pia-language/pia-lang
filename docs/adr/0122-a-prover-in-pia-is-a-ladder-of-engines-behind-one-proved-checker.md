# 122. The prover written in Pia is a ladder of small engines over one goal graph, trusted only through one proved checker; the goal survey and the goal graph come first, as verifier speed work

Date: 2026-12-09

Status: Accepted (2026-12-09, with Dean's answers below). Amends [ADR 0084](0084-release-0-5-0-gates.md): the order of the milestone's libraries, and what is proved. The design was reviewed as a visual document first: [A prover for Pia, written in Pia](https://claude.ai/artifact/BZhkr7z9eJ7jZdc8o6KYUV), which holds the diagrams, the worked examples, the prior art and the measurements this ADR cites.

Amended 2026-12-25 by [amendment 1](#amendment-1-2026-12-25-the-contract-and-law-stages-are-checked-contracts-first) below: what phase 2 checks, and in what order. Amended 2026-12-28 by [amendment 2](#amendment-2-2026-12-28-one-core-with-kernels-over-a-graph-of-goals): the ladder's engines become kernels that share one proved core.

Priority (Dean, 2026-12-09): low. Nothing here joins the release being cut now or competes with it. Its issues are labelled `release: next` or `release: later`.

## Context

Dean asked (2026-12-08) for the research and design of a faster prover for Pia, written in Pia, that mixes what Pia uses of Z3, MLIR's Presburger library (FPL), part of what Lean does, and interval analysis: how much work it is, and the risks of doing it and of not doing it.

[ADR 0084](0084-release-0-5-0-gates.md) already makes a solver in Pia a roadmap milestone, and says the first SMT theories are chosen by a survey of the goals `piac` sends to Z3. This ADR ran that survey once, by hand, over the proof benchmark corpus (`tools/bench/corpus.txt`, 325 files, 63,820 goals, Z3 5.4.1, `--jobs=4`), and it changes the plan:

| Decided by | Goals | Share |
| --- | --- | --- |
| Intervals | 2,298 | 3.6% |
| Presburger (FPL), about 4 ms a goal | 13,661 | 21.4% |
| No Z3 call, inside generic functions | 24,962 | 39.1% |
| Z3 | 22,899 | 35.9% |

- **64% of goals never reach Z3**, and Z3 calls are 49% of proof thread time. The other half is the verifier building each goal's query and passing it across as text (#978, #1086). The front end is under 1%.
- **81% of the goals Z3 solves are quantified goals over arrays and spec functions**, holding 76% of Z3's time. Bit-level goals are 5%. Goals with only linear arithmetic are 1.8%, and FPL should have taken them (#1116).
- **5% of Z3's goals take 65% of its time**, and the top 100 goals hold 41.5% of its cost. The median Z3 goal takes 55 ms.
- **Some slow goals are invisible to the cost gate**: `Time.pia:361` takes 63 s at a cost of 19,378, because Z3's resource counter does not count lazy bit-blasting of division (#1115).
- **Proof memory peaks are large**: 21 files peak over 1 GB, and `size_classes.pia` reaches 7.5 GB (#1113).

ADR 0084 starts with a CDCL SAT solver. For Pia's own goals that is the far end: the load is quantifier instantiation over arrays and uninterpreted functions, and a SAT core serves 5% of it.

## Decision

### 1. A ladder of engines over one goal graph

Each function's goals are built once into one hash-consed term graph, shared by every goal of the function, instead of one MLIR module and one SMT-LIB text per goal. Engines read the graph in order, cheapest first, and a goal stops at the first engine that decides it:

1. **Ranges and known bits**, today's interval analysis.
2. **Equality and arrays**: congruence closure, with read-over-write.
3. **Linear arithmetic**, today's Presburger stage, with Farkas certificates.
4. **Products**: bounded nonlinear steps, as [ADR 0066](0066-int-blasting-for-nonlinear-goals.md) does by int-blasting.
5. **Bits**: a bit-blaster, a CDCL core and LRAT proofs.
6. **Quantifier instantiation** by triggers, driving engines 2 to 5.

The ladder implements what Pia's goals need and nothing more (Dean, 2026-12-09). It reads the `smt` dialect operations `piac` emits, not SMT-LIB: no general front end, no logics Pia does not use, and no tuning for other tools' benchmarks. That is what keeps it small enough to live in the core.

Z3's place shrinks in three steps, each useful without the next:

1. **Not trusted** (phase 2): an answer from Z3 counts as checked only when the proved checker accepts a certificate for it. A Z3 bug can then lose a proof, never grant one.
2. **Not in the process** (phase 7): Z3 runs behind the solving interface of [ADR 0115](0115-proofs-keyed-by-their-queries.md) as an external verifier, so a crash in it is a failed goal, not a failed compiler.
3. **Not shipped** (phase 8): `piac` works without Z3 installed. Z3 becomes an optional second opinion (`--solver=both`) and the fallback for goals the ladder does not decide, which the report names.

Until step 3, Z3 stays behind the ladder as the fallback, and as a source of hints (an unsat core or an instantiation the ladder can replay and check). Lean stays for what needs Mathlib ([ADR 0061](0061-lean-proved-facts.md)). Every engine's cost is a count of its own steps, so cost is deterministic and has no blind spot.

### 2. Only the checker is proved (Dean, 2026-12-09)

Engines are ordinary, untrusted Pia code. Each answer of "proved" comes with a certificate, and one small checker, written and proved in Pia, accepts or rejects it. A goal is trusted only through the checker. This is what Lean's `bv_decide`, cvc5's proof checking and CakeML's `cake_lpr` do, and it leaves the engines free to change for speed.

This replaces ADR 0084's wording that the SAT solver's parts are "each proved against a model of propositional logic". Its library 3, the proved checker, becomes the one trusted part. An engine is proved itself only if producing or checking its certificates turns out to cost too much, and that is a later decision of its own.

How the checklist of [docs/adr/README.md](README.md) holds: the default stays the strongest guarantee, because a goal without a checked certificate is reported as proved by the engine that claimed it (Z3 today), never as checked. No public API gains a stand-in. No version is named. The deferred steps are listed in section 4; none leaves a shipped abstraction weaker than its name, since Z3 keeps deciding every goal the ladder does not.

### 3. The phases, by size

Sizes compare the phases with each other (S, M, L); they are not durations.

| Phase | What | Size | Language |
| --- | --- | --- | --- |
| 0 | The goal survey as a standing tool and report | S | Python, C++ |
| 1a | Per-module and per-function facts computed once, not once a goal (#1146) | S | C++ |
| 1b | A direct bridge from the `smt` dialect to Z3's API, with no text between | S/M | C++ |
| 1c | The goal graph: one term graph per function, shared by its goals | M | C++ |
| 2 | Certificates for today's engines, and the proved checker | M/L | Pia, C++ |
| 3 | Ranges and linear arithmetic in Pia | M | Pia |
| 4 | Equality, arrays and products in Pia | M | Pia |
| 5 | Quantifier instantiation and the search core | L | Pia |
| 6 | Bits: bit-blaster, CDCL, LRAT | M/L | Pia |
| 7 | The Pia ladder first, Z3 behind it and out of the process | M | Pia, C++ |
| 8 | Z3 optional: not shipped as a core dependency | L | Pia |

Phases 2 and 3 need one library first (Dean, 2026-12-09): **proved arbitrary-size integers and rationals in Pia** (#1147). Goals are stated at 68 or 132 bits, but deciding them is exact arithmetic that outgrows any fixed width: simplex pivots and cuts, int-blasted goals, and above all the checker, which adds up a Farkas certificate's scaled rows and could otherwise only reject on overflow. The Presburger stage uses LLVM's `DynamicAPInt` for the same reason. The library has a one-word fast path and limbs on an allocator beyond it, and is written in Pia; GMP's licence rules it out.

Engines 1 and 5 need its sibling (Dean, 2026-12-09): **proved bit vectors of any size** (#1148), sharing the same word loops. It has three shapes: wide fixed-width values with the bit-vector operations, for known bits, constant folding and models; dense bit sets on `Pia.Simd` and the target's popcount and bit-scan instructions; and compressed bit sets behind the same contract, built only if measurements on the prover's own sets and on general workloads say they pay. Both libraries are general ones, held to being competitive with what they would replace.

Phase 5 is the largest unknown, because 81% of the load sits there and the hard tail lives there. Phase 8 may never finish, and nothing before it depends on it.

### 4. Phases 0 and 1 come forward (Dean, 2026-12-09)

Phases 0 and 1 are verifier speed work that pays whether or not any engine is ever written in Pia, so they leave the solver milestone and become ordinary `performance` work for the next minor release, at low priority:

- **Phase 0**: `tools/bench` gains a survey that classifies every corpus goal by the engine that decided it and, for Z3's goals, by kind (quantified, arrays, bits, linear, products, reals), with counts, cost and time. It becomes ADR 0084's recurring survey (#1142), and before any engine is written it gives the projection of how many goals that engine would take.
- **Phase 1** is split in three (Dean, 2026-12-09), smallest first, each measured before the next. Stack samples of `BtreeMap.pia` proving on 4 threads put 34% of running thread time in the `Encoder` constructor's two walks of the whole module for every goal, 28% in Z3, 13% in the Presburger stage, and about 10% in printing the SMT-LIB text and Z3 parsing it back.
    - **1a**: compute the facts that depend only on the module or the function once (#1146).
    - **1b**: a bridge that walks the `smt` dialect's operations and builds Z3 terms through Z3's API, so solving needs no text. MLIR has only a text exporter (`ExportSMTLIB`), so the bridge is written here, in a shape that can be offered upstream to MLIR as an optional Z3 back end. Text is still written where it is the product: goal files ([ADR 0115](0115-proofs-keyed-by-their-queries.md)) and `--dump-smt`. A proof's cache key must not change with the route, so the key stays the text's hash until a hash taken from the operations is shown to be equivalent.
    - **1c**: the goal graph, which is the rest of what #978 and #1086 ask for.

Phases 2 to 8 stay at the milestone [a solver in Pia](../roadmap.md#a-solver-in-pia), in the order above. ADR 0084's libraries keep their gates, in this order: the survey, the proved checker, the SMT layer by engine as the survey ranks them, the SAT core, then parallel search. `--solver=pia` and `--solver=both` are unchanged. The SAT competition demo, and the incremental interface and models that [ADR 0095](0095-ui-components-laid-out-by-the-pia-solver-in-wasm.md) needs, are unchanged and arrive with phase 6.

## Consequences

- The first speedup comes from the verifier, not from a new solver, and it is measurable against the corpus numbers above.
- The trusted base can shrink before Z3 is replaced: from phase 2, a goal Z3 or FPL proves with a certificate is checked by proved Pia code. Goals without one say so in the report.
- Parity with Z3 on the hard tail is not promised. The tail is also where a layered theory in the library does more than a solver change (CLAUDE.md, "Design gaps"), and that rule stands.
- Two provers run side by side for most of the plan, and `--solver=both` reports every disagreement as a bug.
- Not building it leaves Z3 as the whole trusted base (Pia carries patches for two Z3 bugs found in one month, one a use-after-free), proof memory at up to 7.5 GB a module, slow goals the cost gate cannot see, and the browser tutorial and the reproving of untrusted prebuilt modules ([ADR 0111](0111-signed-provenance-for-modules.md)) depending on shipping all of Z3.
- Nothing GPL is used. The prior art is cited as design, not code.

## Amendment 1, 2026-12-25: the contract and law stages are checked, contracts first

Status: Accepted (Dean, 2026-12-25). The design was written as a visual document first: [The contract and law stages, stated and checked](https://claude.ai/artifact/EnqLYkgtNtzNoySEEKjJia), with the diagrams, the worked examples, the prototypes and the measurements.

### Why

Phase 2 was certificates for the engines' answers. A count of the prover's bugs found few that a checked answer would have caught: of the 53 false proofs read, none came from Z3 answering `unsat` wrongly. They came from the stages before it, which decide what the goals are and what each may assume. Dean asked (2026-12-25) to start the proved checker now, in Pia, in parallel with the next release, to leave the Presburger stage (FPL) as it is, and to formalise the contract stage and the law stage. He then chose the contract checker as the first to build.

### Decision

1. **Two stages get rules stated in Lean, and a checker in Pia proved against them.**
    - The **contract stage** turns `requires`, `ensures`, invariants and calls into goals. Its rules say, for each core op, which goals it raises and what is known after it.
    - The **law stage** closes a goal by applying laws (a theory's axioms, lemmas, spec definitions, quantified contract facts) at given terms. Its proof is that list, and each law's guard must be met by an earlier step.
2. **The C++ stages and Z3 search, and the checkers do not.** A checker reads what a stage wrote and accepts or refuses it, so a wrong goal, a wrong fact or a misused law can lose a proof but not grant one.
3. **The contract checker recomputes and compares.** It works out from the core ops which goals the rules ask for, and does not read the encoder's own account of why a fact is allowed. A proved goal may assume fewer facts than the rules allow, never more.
4. **It is built in two halves.**
    - **Coverage**: every goal the rules ask for was raised, and is settled by a proof, or by a named rule that lets another proof stand in for it (a generic's proof, another module's, a theory's model). This needs the core ops and a list of goals by op, and no terms, so it does not wait for the goal graph.
    - **Facts**: no goal assumes more than the rules allow. This needs each goal's facts and claim as terms, which is the part of the goal graph (phase 1c, #978) that is built for it.
5. **piac writes one canonical binary file for it**, the *core file*: each function's core ops, its contracts, its goals by op, and how each goal was settled. It follows the rules verdicts and manifests follow ([ADR 0115](0115-proofs-keyed-by-their-queries.md), amendment 2): one encoding, and a reader that accepts only what it would write. The Pia library that reads it is the first piece of an IR in Pia. It writes MLIR later, when Pia code starts to produce goals.
6. **FPL stays trusted, and is named.** A goal whose arithmetic FPL decides is reported as checked with its arithmetic by Presburger. Farkas certificates leave phase 2, and so does its need for #1147, since both checkers compare terms and compute with none.

### Order

These replace phase 2's row in section 3:

| Step | What | Size | Language |
| --- | --- | --- | --- |
| 2a | The core file, and the coverage half of the contract checker | M | C++, Pia |
| 2b | The contract rules in Lean, widened: first when another proof may stand in, then buffers, module state and erased calls | M | Lean |
| 2c | The goal graph (phase 1c), as far as each goal's terms in the core file | M | C++ |
| 2d | The facts half of the contract checker | M/L | Pia |
| 2e | The law checker, with its lists taken from Z3's proofs | M/L | Pia, C++ |
| 2f | A law search of our own, before Z3 | L | Pia, C++ |

2a and 2b go side by side. 2a changes no query, so no proof cost and no cached proof moves.

### What was measured

- **Coverage can be read off the core ops.** A throwaway script counted six kinds of goal in `piac --emit=mlir` and compared them with the goal report: every count agreed on 211 of the 315 files of `tests/verify` that ran. Of the 104 that differ, 75 hold generic instances. Five of the others were looked into, and came down to rules the small model lacks or to the script's own counting. The rest are unexplained, and explaining each one is part of 2a.
- **The rules in small are sound.** A Lean model of the contract stage over a core language of assertions, calls, branches and loops proves that a program whose goals all hold breaks no assertion and meets its contracts, and that leaving out the goal for `main`'s precondition (#1691) breaks this. It has no buffers, aliasing, module state, `spread`, errors, overflow or division.
- **The law checker works in small.** About 150 lines of Pia, all 125 goals proved.
- **Law lists are short.** Of 394 sampled goals that Z3 proved, 95% used at most three instances and none more than nine. The sample leaves out the trees, the hash maps and the heaps, which hold the hardest goals.

### What stays trusted

- **IRGen**, from source to core ops. A goal it should have written into the core ops and did not, as in #1688, is outside both halves.
- **Ownership, aliasing and escape rules**, until the Lean rules cover loans and slot states.
- **FPL**, and Z3 for the products, divisions and bit operations left after the instances (35% of the sample).
- **piac's proof of the checkers**, which uses Z3. Their central lemmas are to be proved in Lean as well, and the law checker run on its own goals. What is still left to Z3 is listed.

### How this holds against the ADR checklist

- **Strongest guarantee by default.** Nothing is relaxed: every goal is still proved as it is today, and a check is added. A goal without one is never called checked. An unchecked goal is a line in the report, and a nightly run fails when a file has more of them than `tools/pia-check/gaps.json` lists; when the list is short enough to make any of them an error is still open.
- **Deferred steps.** After 2a alone, a program is checked for missing goals, not for facts its goals should not have assumed, so the report must say *coverage checked* and never *checked*. After 2d, law use still rests on Z3 until 2e, and the report says so.
- **No version numbers, no workarounds in public APIs, like-for-like benchmarks.** No version is named, no public API changes, and no comparison is made.

## Amendment 2, 2026-12-28: one core, with kernels, over a graph of goals

Status: the direction is Accepted (Dean, 2026-12-27, in comments on the design document): one core, all in on the graph solver, a first set of kernels, and a catalogue that more join. The order below is a proposal, and each step is a pull request of its own. The design is in the same document, [The contract and law stages, stated and checked](https://claude.ai/artifact/EnqLYkgtNtzNoySEEKjJia), from "A goal graph that computes by refinement" on.

### Why

Amendment 1 left the search to Z3 and checked the lists it gives. Since then `pia-check --solve` has shown that a search whose every step is proved as it is taken needs no certificate, and reaches 6,467 of the 6,878 goals of the core library and the feature tests. What it lacks is a way to grow: each new rule is written into one search. Z3 has the opposite trouble. Its tables of instances grow with every quantified fact, whether a goal needs it or not.

### Decision

1. **One graph per module.** Its nodes are definitions, contracts, laws and answers, and its links are typed: type of, contract of, definition of. A goal follows only the links it needs, and stops at what another module's interface promises. A quantified fact is a node with parameters, and its answer at given values is kept.
2. **One proved core.** It opens a definition, works out numbers, puts a sum in normal form, solves a sum for one of its unknowns, and applies induction to a claim given as a parameter. Everything else only suggests claims and values to it, Z3 included.
3. **Kernels plug into the core.** A kernel is a type of question, its answer, and one law, proved once: when it says yes, the claim is true. So a kernel adds nothing to trust. More join through a catalogue, first for theory resolution and then for resource mapping, which includes what memory may be read and written.
4. **Kernels share facts in rounds, to a fixed point.** Facts are only added, and no kernel answers from what is *not* known. Limits count rounds and steps, never seconds. The end is the same whatever the order.
5. **A kept answer lists the facts it used.** Refinement is to copy a thing and edit it, so any requirement may change, and only the answers that used the changed part are asked again.
6. **A kept answer is promised, derived or private.** Promised ones are in the interface, by `ensures` or by `@export` on the line. Derived ones can be looked at, and depending on one is a lint. Four are derived automatically to start with: the range of a result, the parameters it equals, the buffers a function leaves unchanged, and what must hold on entry.
7. **A goal with no answer is the author's to close**, with a contract or a theory that links what is missing. The solver does not guess further.

This replaces section 1's ladder in one way: the engines are kernels that feed each other facts, and not steps tried in turn. It replaces section 2 in another: the core and the kernels are proved, and write no certificates. FPL stays, and Z3 stays the fallback.

### Order

| Step | What | Size |
| --- | --- | --- |
| 3a | The core: the rounds and what an answer used first, then its five steps | L |
| 3b | The graph of a module, with typed links | M |
| 3c | The first kernels: equality, order, sums, bits, ranges, state | L |
| 3d | The catalogue: theory resolution, then resource mapping | L |
| 3e | The author's links, `@export` and the lints | M |
| 3f | The graph solver goes first, with Z3 for what is left | L |
| 3g | The rules proved in Lean today, proved in Pia | M |

The rules of the contract checker that say what a goal asks go on beside these.

### What was measured

- **Few goals need a law.** A trial of the rounds in Python, with Z3 and no quantifiers in the place of the kernels, settled 1,303 of 1,313 goals sampled from five modules: the rope, the red-black tree's insert, the B+ tree's rebalance and node insert, and the flat map. None took more than four rounds, and about 85% needed no law. Proving `HashMap.pia` ran out of memory on the shared machine, so it is not in the sample.
- **Order and equality have to be kernels.** Written as laws, transitivity of `less` and `same` gave 2,732 instances in the fourth round alone. That equal keys give equal answers never settled as a law.
- **Any order ends the same.** `tools/pia-check/Rounds.pia` proves it of rules over facts: the rounds end, with every rule kept, and with only what is so in every world that keeps them. It also proves that the facts marked for an answer are enough for it, and that rules may be added between rounds. All 362 goals are proved, in 15 seconds of processor time.
- **A kernel fits, and its *no* means no.** `tools/pia-check/Equality.pia` is the first one, and runs in turn with the rounds until neither adds a fact. It proves that every fact added follows, and that the facts it ends with are themselves a world that keeps every rule, so what it leaves out does not follow. All 821 goals are proved, in 50 seconds of processor time.
- **Kernels fit together.** `tools/pia-check/Kernels.pia` states a kernel as a concept with one law, and its loop is proved from that law alone. `tools/pia-check/Order.pia` is the second kernel, and `tools/pia-check/Both.pia` proves that two kernels are one. So the loop runs equality and order in turn with no proof of its own for the pair, and `tools/pia-check/testdata/both_run.pia` has a fact that takes both.
- **The loop works under a goal's assumption.** `decide` takes `h`, that a goal's assumption holds, and promises what it finds only in worlds where it does. A goal is proved by the fact that no world has: once that is known, `h` is false. A case split is the same call with one more assumption.
- **A search needs no proof where its answer is checked.** `tools/pia-check/Sums.pia` is the third kernel, for sums with a bound. A yes says how many times each known row is taken. The kernel adds those rows up with a proved check before it writes the rule, so the search that finds the numbers can change, or give up, without touching a proof. It was an elimination of one term after another first. That ran out of rows on real goals, so it is the simplex method now, and its check stayed as it was. For that each note of a rule has a number beside the fact it names. What it gives up is a claim about a no: this kernel's `spent` says nothing.
- **State is a walk, not an axiom.** `tools/pia-check/Memory.pia` is the fourth kernel. A memory is one of its own, or another with one cell written or with a span of cells that may hold anything now, and a read is answered by the walk back through the writes to other cells. A world needs only values for the terms that reads give, not arrays, so its fairness is two statements about where those walks end. Its `spent` says nothing yet.
- **Bytes are a walk over ranges.** `tools/pia-check/Bytes.pia` is the same kernel for memory seen as bytes (#1300). A write is to a range of an allocation, and the walk goes past those that a claim says are to another allocation, or before the read's range, or after it. It ends at the write to exactly that range, so a read that a write only overlaps has no value: a torn read is never answered. A pointer's tag, the allocation that it may reach, and the state of a range, such as who it is lent to, are two more stores for the same proof. A write of a state gives it to each range within its own. So the kernel answers what a free list's pop asks: that the first word of a block is still the pointer that the push wrote, with its tag, and that the block is on the list. `tools/pia-check/testdata/bytes_run.pia` asks it that. All 611 goals are proved. Goals are not laid out for it yet.
- **A new kernel is a law and a search.** `tools/pia-check/Asking.pia` proves once, for any kernel that answers one question at a time, that its rules fit the tables, need only what is known and stay shown when more is written. The kernel gives what its notes show, why that holds in every fair world, and how to find them. `tools/pia-check/Claims.pia` has the claims that kernels share: two terms are the same or are not, or one is less than or at most the other. `tools/pia-check/Operators.pia` is the first one written on both. It compares what an `and`, an `or`, a product, a shift or a division makes with other terms, in twelve ways that each ask a few claims of the same kind.

- **Laying a goal out needs no trust.** `tools/pia-check/Laying.pia` turns a goal of a core file into the kernels' numbers, facts and first rules by a search that nothing trusts, and gives each rule a reason. `tools/pia-check/Front.pia` proves that where each entry and each reason holds up and the kernels find the fact that no world has, no world refutes the goal. The world that the kernels need, a value for each number, is given by the terms' own values, and by definition for the numbers that are no term's, so the check asks nothing of it. Where the kernels are stuck, `Front.pia` proves that one of two facts must hold and refutes the goal under each. Of the goals in 234 core files, it proves 5,283 and the first solver 5,233. It misses 21 of the first solver's, and 71 of its own are ones that the first misses. So `pia-check --solve` tries it first, and the first solver takes what it leaves.

### What stays trusted

What amendment 1 lists, and Z3 for piac's proof of the core itself, until the core proves its own goals.

### How this holds against the ADR checklist

- **Strongest guarantee by default.** Nothing is relaxed. Every goal is proved as it is today until step 3f, and after it by a proved solver or by Z3, and the report says which.
- **Deferred steps.** Until 3f nothing that ships rests on the graph solver: `pia-check --solve` only counts what it proves, so no name promises more than is there. The goals left to Z3 after it are named in the report.
- **No version numbers, no workarounds in public APIs, like-for-like benchmarks.** No version is named. `@export` is new syntax, and gets its own design before it is built. No comparison of speed is made.
