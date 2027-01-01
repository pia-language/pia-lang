# 98. The optimiser uses only facts that Z3 or Lean proved, each tied to its goal, and trusted facts are an opt-in listed in the trust report

Date: 2026-11-30

Status: Accepted (Dean, 2026-12-01, with section 6 added at his request). Steps 1 to 3 built (#678, #684); step 4 goes with #658.

Note ([ADR 0118](0118-versioning-and-a-roadmap-without-version-numbers.md), 2026-12-06): the release this ADR calls 0.1.1 is 0.2.0, and a step outside 0.2.0's [cut](../roadmap.md#020-the-cut) goes to the next minor release. Where it names a later release, read the [roadmap](../roadmap.md)'s milestones.

Builds on [ADR 0013](0013-auto-vectorisation.md) (vectorisation through LLVM), [ADR 0023](0023-minimal-core-self-hosted-stdlib.md) (`assume` and `@trusted` code), [ADR 0024](0024-published-proof-certificates.md) (certificates), [ADR 0036](0036-library-theories.md) (theories and their axioms), [ADR 0061](0061-lean-proved-facts.md) (Lean proofs) and [ADR 0065](0065-lowerings-written-in-pia.md) (lowerings, proved since #630). Part 3 of the optimisation plan (https://claude.ai/artifact/HzrvYvzrSfMhyoFnxv1RCz), tracked by #686. This ADR is #678. #679 to #685 build on it.

## Context

Dean set the direction on 2026-11-30: as much as possible in MLIR, then stock LLVM at O3, then "additional opportunities for optimisations unique to Pia given the proven contracts". On the plan doc he decided what those opportunities may rest on:

> Only Z3 or Lean proved. It should be an opt-in to which extends to trust.

He scheduled the whole of Part 3 for 0.1.1.

Two proved facts reach LLVM today:

- **`nsw`/`nuw`** on `add`, `sub`, `mul` and `shl` under `@overflow(proof)` (#647). The proof that the value fits its type is the fact.
- **`noalias`** on buffer parameters that every call proves apart (#644, #647, #677). IRGen lists them in a `pia.apart` function attribute, and codegen's `markNoAlias` applies it.

Both rest on one module-wide switch. `pia.unproved_accepted` is set when `--allow-unproved` accepted any goal, and `provedFacts` in `src/codegen/Codegen.cpp` then drops every fact in the module. That is sound, but it is blunt in two ways.

1. **Too much is lost.** One accepted goal anywhere turns off every fact everywhere, even the facts whose goals were proved.
2. **Trusted premises are not checked.** A goal that Z3 discharged counts as proved even when its proof used a trusted premise:
   - an `extern`'s contract;
   - an `assume` in a `@trusted` file;
   - a theory's axioms with no model (ADR 0036);
   - `import ... trusting`.

   Item 2 falls short of Dean's rule. A wrong `ensures` on `extern "memcpy"` is a bug in the trusted base. Today it can also make LLVM delete a bounds check that the proof never covered.

The next issues each add a kind of fact:

- #679: `dereferenceable`, `nonnull`, `inbounds`;
- #680: `range` metadata;
- #681: trip counts, `mustprogress`, loop metadata;
- #682: `llvm.assume` of proved asserts and invariants;
- #683: `memory(...)`, `willreturn`, `nounwind`;
- #684: callee `ensures` across modules;
- #685: whole-program specialisation.

Each kind needs the same answer to three questions: which goal proves this fact, was that goal proved, and on what premises. If every kind answers them its own way, as the two kinds above do, the rule will drift.

The verifier already knows the premises. With `--trust-report --why`, each outcome carries `axiomsUsed`, taken from Z3's unsat core over tracked axiom assertions (`coreAxioms` in `src/verify/Verifier.cpp`). `assume`s are tracked the same way (`q.assumes`). Lean-proved lemmas are a separate trust class already (ADR 0061, section 4).

## Decision

### 1. A fact names its goal

IRGen gives every obligation it emits a stable goal id: ADR 0079's obligation id, which is the function, then the goal's index in walk order (section 6). Its `pia.claim` text and location stay with it for messages and for `--allow-unproved=<file:line>`. Any op or function that codegen may optimise from a goal gets a `pia.fact` attribute. It holds the kind of fact and the ids of every goal it rests on:

```mlir
%s = pia.add %a, %b {pia.fact = #pia.fact<nowrap, goals = ["f/3"]>}
func.func @axpy(...) attributes {pia.fact = #pia.fact<apart, args = [1, 2], goals = [...]>}
```

A fact that rests on several goals is kept only if every one of them qualifies. The apart fact is an example: it rests on the overlap goal at every call site. The attribute replaces `pia.apart` and the overflow-mode test in `provedFacts`. Those become the first two kinds, `apart` and `nowrap`.

### 2. Proved, trusted, or neither

After verification, each goal falls into one class:

| Class | Meaning | Feeds the optimiser |
| --- | --- | --- |
| **proved** | Z3 discharged it, or a Lean receipt did (ADR 0061), and the premises its proof used contain no trusted item | always |
| **trusted** | discharged, but its unsat core names a trusted item: an `extern`'s contract, an `assume`, an unmodelled theory axiom, a `trusting` import, or a lowering not proved (ADR 0065, section 3) | only with `--optimise-from=trusted` |
| **unproved** | failed, timed out, or accepted by `--allow-unproved` | never |

The premises come from the unsat core, as `--trust-report --why` already gets them. Two costs keep this cheap:

- **No core when nothing is trusted.** Only a goal whose query contained a tracked trusted premise needs a core. A query with none is proved outright. This is the common case: the library has no externs above `Pia.Sys`.
- **The cache stores the class.** The proof cache stores the core's trusted items with the result, as it already does for `axiomsUsed` under `trackAxioms`. A cached goal therefore keeps its class without being solved again.

If no core can be had, every premise the query was given is taken as used. That can only move a goal from proved to trusted, never the other way.

Unproved goals never feed the optimiser, even with the opt-in. A goal that was accepted is a known hole, not a premise someone vouched for. Optimising from it would turn "this might be wrong" into undefined behaviour. The opt-in extends trust to what the trust report already lists, and no further.

### 3. One step resolves facts, before contracts are erased

`resolveFacts(module, outcomes, policy)` runs in piac after verification and before `eraseContracts`:

- it keeps each `pia.fact` whose goals all qualify under the policy;
- it removes every other `pia.fact`;
- it records each kept trusted fact for the trust report.

Codegen then reads `pia.fact` and nothing else. It never asks whether a module was proved. This makes the rule a property of the pipeline, not of each lowering. A new kind of fact (#679 to #685) only adds a case to the codegen step that consumes it.

A build without `--verify` has no outcomes, so `resolveFacts` drops every fact. `pia.unproved_accepted` and `provedFacts` are removed.

### 4. The opt-in, and what it reports

`piac --optimise-from=proved` is the default. `--optimise-from=trusted` also uses trusted facts. The flag takes a value rather than being a switch, so a later class can be added without another flag; a class for facts proved only in Lean is one possibility.

With the opt-in, `--trust-report` gets a section, "optimised from trusted premises". It lists each kept trusted fact: its kind, where it applies, and the trusted items its goal used. In the same style as the report's other lines:

```
f.pia:12:7: noalias on 'dst' rests on the contract of 'memcpy' (extern)
```

The trust report is already how a reader audits what a build believes. This puts what the optimiser believes beside it.

### 5. Certificates record the policy

A certificate (ADR 0024) records the `--optimise-from` policy. With `trusted`, it also records the trusted facts used. `pia-cert` prints both. A binary built with the opt-in says so in its own certificate, so trusting it is visible to whoever links it.

Across modules (#684), a callee's `ensures` is a fact for the caller only if the callee's certificate says that goal was proved. A trusted callee `ensures` is a trusted fact in the caller.

### 6. Facts are written into Pia IR and into debug info

Dean, approving this ADR (2026-12-01): "I also want the computed facts to show up in the bytecode and in debug info". Every fact is written down, including the ones `resolveFacts` dropped. A reader can then see what the optimiser was given, what it was refused, and why.

**In Pia IR ([ADR 0079](0079-pia-module-format.md)).**

- `#pia.fact` is an attribute of the ops and functions it is on, so section 3.2 already writes it losslessly. The schema gains its kinds and fields.
- The goal ids in a fact are ADR 0079's stable obligation ids (the function, then the goal's index in walk order). They are not a second scheme, so a fact's goals are rows of the module's proof table.
- The proof table gains a column for each goal's class: proved, trusted with the trusted items its core named, or unproved.
- Whether a fact is kept follows from its goals' classes and the policy recorded beside the table, so it is never stored twice.
- Reading a module back gives the same facts and the same decisions without solving. The proof table's hash already ties them to the certificate.

**In debug info.** `resolveFacts` keeps a module-level list, `pia.resolved_facts`, that survives `eraseContracts` and the lowering to core. Per-op attributes do not reach `lowerToLLVM`, so the debug-info emitter reads this list instead. Each entry holds:

- the fact's kind;
- its class (proved or trusted), or why it was dropped (unproved, or trusted without the opt-in);
- its goal ids;
- the `FileLineColLoc` of the op or binding it is about;
- the enclosing function's symbol;
- when it is about a parameter or a `let`, that value's source name and argument index.

Under `-g` (#658), that list becomes debug info in two places:

- **Facts about a function, a parameter or a variable** become `DW_TAG_LLVM_annotation` children of the DIE they describe: the `DISubprogram`, a parameter's or a local's `DILocalVariable`. The annotation's name is `pia.fact` and its value is the entry as text. `DIBuilder` already emits these, as BTF annotations, and debuggers that do not know them skip them.
- **Facts about an op**, such as `nowrap` on one `add`, have no DIE. They go into a `.debug_pia_facts` section, versioned and documented in `docs/abi.md`. Each record holds the function's linkage name, the source location as in the line table, and the entry's fields. The name starts with `.debug_`, so `strip -g` removes it with the rest of the debug info.

A build without `-g` carries none of this, and nothing is added to `.text`. This is #658's rule that debug info changes no code. `pia-cert facts <binary>` prints both, joined to the line table, so a reader sees each fact at its source line beside the code it changed. On Mach-O, the step checks that `dsymutil` carries the section into the `.dSYM`. If it does not, the section goes in the `__PIA` segment beside the certificate, still only under `-g`.

## Consequences

- **The rule is enforced in one place.** Codegen sees only facts that passed `resolveFacts`, so no lowering can use a goal that was not proved.
- **Accepting a goal costs less.** Accepting one goal with `--allow-unproved` drops only the facts that rest on it, not every fact in the module.
- **Some facts are lost.** Code that calls an `extern` with a contract loses the facts whose proofs used that contract, unless the build opts in. This is the point of the rule, but it can cost speed in code over POSIX. `docs/codegen.md` says how to see which facts were dropped and why. Facts left after the opt-in show in the trust report; a `--verify-stats` count shows the facts dropped by the default.
- **Proving costs a little more.** Unsat cores for goals with trusted premises cost solver time. This is measured on the proof benchmark before the step that adds it merges. If it is above the noise, cores are taken only for goals that carry a fact.
- **The interface, certificate and IR formats change.** Interfaces carry each exported contract's class. Certificates carry the policy and the trusted facts. The proof table carries each goal's class. [ADR 0079](0079-pia-module-format.md)'s format version goes up.

## Steps

1. **Goal ids and `pia.fact`.**
   - Goal ids on obligations.
   - The `#pia.fact` attribute.
   - `nowrap` and `apart` move onto it.
   - `resolveFacts` with the proved/unproved split only, which replaces `pia.unproved_accepted`, and its `pia.resolved_facts` list (section 6).
   - Tests: a fact from a failed or accepted goal never reaches LLVM IR; an accepted goal elsewhere in the module does not drop it.
2. **The trusted class.**
   - Unsat cores over trusted premises, cached.
   - `--optimise-from`.
   - The trust report section.
   - Tests: a `nowrap` fact whose goal used an `extern`'s `ensures` reaches LLVM IR only with `--optimise-from=trusted`, and is then reported.
   - As built: a goal's premises are everything its query was given (each `assume`, each callee whose `ensures` it assumed, each axiom), not its unsat core, so a goal that could have been proved without a trusted item may still be trusted. That is the conservative case of section 2: a goal can only move from proved to trusted. A core alone is not enough, since the goals before it in the function are assumed untracked and can stand in for any premise; narrowing needs those tracked too. Built in #758: a build or `--trust-report` solves each trusted goal a `nowrap`, precondition or invariant fact rests on, and each trusted goal their cores name, again with its earlier goals (`goal k`), its loop invariants (`invariant n`, which rest on the invariant's goals) and callees' `ensures` (`contract f`) tracked as well as `assume`s and axioms, and a goal is trusted only if its core names a trusted item or a trusted goal, to a fixpoint. A callee's contract used as a pure call's definition is not tracked and stays a premise; a tracked solve that does not finish keeps every premise. A callee imported from another module counts as proved until step 3 records each exported contract's class.
   - As built (#2532): an extern's contract is its types as well as its clauses. `int{0..1000}` from C is an `ensures` in all but name, and no query lists it as a premise, so a function that is given such a value by a trusted callee has all its goals and ranges trusted. That follows the value within the module: a parameter or `requires` that a call gives from something trusted makes the callee's facts trusted, and a module state does the same between the functions that use it. The rule is by function, not by value, so it can only move a fact from proved to trusted. An exported function's facts still take its `requires` and its parameters' types from callers in other modules as given.
3. **Certificates and interfaces** record the policy and each exported contract's class (with #684).
   - As built (Dean chose this, 2026-12-02): `piac --emit=interface` marks an export `@trusted` when its contract may rest on a trusted item, read conservatively from the source and the imported interfaces' marks, before proving, so modules still prove in parallel. Compiling the module refuses an object whose interface exports as proved a function the verifier found trusted. The mark is in the interface's text, so the interface hashes certificates already carry make `pia-cert check` refuse a link where an importer saw other marks than the object provides; no new certificate line is needed for it.
   - As built (Dean resumed this step, 2026-12-04): certificate format 4 records the policy, `optimise-from proved` or `trusted`, and with `trusted` one `trusted fact` line for each fact `resolveFacts` kept whose goals rest on a trusted item: its kind, its line and column (not the source's path, so a rebuild from another directory writes the same certificate), the parameter it names, the function, its goal ids (section 6's obligation ids), and the trusted items, in the trust report's words. `pia-cert dump` prints both. `pia-cert check` lists an object with trusted facts as trusted, the way it lists an accepted advisory, and `--require-proved-facts` refuses it. The opt-in is the builder's, so the check does not refuse it by default; a deployment that wants code optimised from proofs alone asks for that. Tests: `tests/codegen/trusted_facts.pia` (dump, check and refusal), `tests/cert/certificate_test.cpp` (the format).
4. **Facts in Pia IR and debug info** (section 6):
   - the schema entries and the proof table's class column, with ADR 0079's step that writes the IR;
   - `DW_TAG_LLVM_annotation`s, `.debug_pia_facts` and `pia-cert facts`, with #658 (`piac -g`).
   - As built (#658): a fact names whether it is about the whole function (`about = "function"`), so codegen need not guess from its location. A fact whose function or parameter has no DIE, such as one about a contract helper's parameter, is a section record too, so none is lost. The section is module assembly, since LLVM loads any global with a named section; on Mach-O it is `__PIA,__facts` from the start, as the linker leaves `__DWARF` out of a binary and `dsymutil` copies only the sections it knows. `pia-cert facts` joins an op's fact to the first address the line table gives its place (docs/abi.md, "Facts in debug info"; `tests/debug/facts.pia`).
   - Tests: a module read back keeps its facts and decisions; a `-g` build lists a dropped fact with its reason; `.text` is the same with and without `-g`.
5. #679 to #683 each add a kind of fact on this footing, and #684 and #685 cross modules.
   - As built (#807): `disjoint`, two accesses of one buffer that never touch the same element. Its goals are those of a probe function the verifier makes for the pair and erases once solved (`f$disjoint$k/i`), like the arm probes of #685 asked only by a build that optimises; they are not rows of the proof table, which records goals that must hold, and a probe that fails drops the fact and is not an error. Codegen turns it into `alias.scope` and `noalias` metadata, each scope declared at the function's entry.
   - As built (#806): `independent`, a loop no two iterations of which touch one element, one of them writing it. Its goals are those of every probe of the loop (`f$independent$k/i`), and, when the loop touches more than one buffer, those its `apart` fact rests on. Codegen puts the loop's loads and stores in an access group the loop names in `llvm.loop.parallel_accesses`.

Each step updates `docs/codegen.md`, `docs/getting-started.md` (the flag) and the `piac-build` skill.
