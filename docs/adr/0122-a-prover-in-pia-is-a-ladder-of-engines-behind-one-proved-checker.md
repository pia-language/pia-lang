# 122. The prover written in Pia is a ladder of small engines over one goal graph, trusted only through one proved checker; the goal survey and the goal graph come first, as verifier speed work

Date: 2026-12-09

Status: Accepted (2026-12-09, with Dean's answers below). Amends [ADR 0084](0084-release-0-5-0-gates.md): the order of the milestone's libraries, and what is proved. The design was reviewed as a visual document first: [A prover for Pia, written in Pia](https://claude.ai/artifact/BZhkr7z9eJ7jZdc8o6KYUV), which holds the diagrams, the worked examples, the prior art and the measurements this ADR cites.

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
