# 102. Theories and models are checked, not trusted: every carrier is inhabited, every axiom can apply, a theory's intended model is part of what is proved, and implementations are proved or tested to refine it

Date: 2026-12-01

Status: Accepted (Dean, 2026-12-02). Dean answered both questions on 2026-12-01, recorded at the end.

Note ([ADR 0118](0118-versioning-and-a-roadmap-without-version-numbers.md), 2026-12-06): the release this ADR calls 0.1.1 is 0.2.0, and a step outside 0.2.0's [cut](../roadmap.md#020-the-cut) goes to the next minor release. Where it names a later release, read the [roadmap](../roadmap.md)'s milestones.

## Context

Dean asked (2026-12-01) for model checking in 0.2.0, in his words "checking that the models are themselves sound rather than being left as assertions the compiler trusts as in today". This is not model checking in the sense of exploring a state space, which [ADR 0053](0053-protocols-checked-by-z3.md) covers with constrained Horn clauses. It is about the models of [ADR 0036](0036-library-theories.md): what a `let model` proves, what it leaves to faith, and how to close the gap.

### What a model proves today

A theory declares sorts, abstract functions and axioms. A model gives each sort a carrier type and each function a definition, and the model check proves every axiom with the model's definitions in place. If it does, the theory is consistent: anything provable from its axioms is true in the model. Clients see only the axioms (sealing), so their queries stay small. ADR 0036 is explicit about the limit: "A model proves that the axioms are consistent. It does not prove that they mean what their names suggest."

The library uses this in earnest. `Pia.Float.Trig` and `Pia.Float.Exp` are proved against theories of the real sine, cosine and exponential whose models are proved in Lean against Mathlib ([ADR 0061](0061-lean-proved-facts.md)); `Pia.Scalar.Fold` has three models (`wrap32`, `widen8`, `float32`); `Target` has one model per target triple ([ADR 0049](0049-targets-are-theories.md)); `Memory` is RC11 with the model `timeline` ([ADR 0052](0052-atomics.md)); and 0.2.0 adds theories of TCP streams, HTTP/2 and Protocol Buffers, each with a model the implementation is proved against ([ADR 0081](0081-release-0-2-0-gates.md)). `piac --trust-report` on every one of these library files lists no trusted axiom. That is true, and it says less than it seems to.

### What is still taken on faith

These were checked with the `latest` prebuilt piac in a cloud session on 2026-12-01.

| Assumption | What happens when it is wrong | Checked today |
| --- | --- | --- |
| **A model's carrier types have values.** SMT sorts are never empty, so a theory's axioms are asserted over a sort with at least one element. | A model whose sort is an empty type (a record whose invariant cannot hold) meets any axioms, contradictory ones included. A function that returns 3 then proves `ensures result = 9`, with `0 trusted items`, and `--check-vacuity` says nothing, since nothing is trusted. The compiled program returns 3. [#741](https://github.com/pia-language/pia-lang/issues/741). | No. This is a soundness hole. |
| **Each axiom can apply.** | `axiom a (x : s) requires f x > 10 && f x < 5 ensures ...` is met by every model, because its `requires` never holds. Usually it is a typo (`>` for `<`), and the fact the author meant is missing. | No: the model check reports `proved: the model 'm' meets the axiom 'T.a'`. |
| **The theory says enough.** | A theory of stacks whose `size_push` says `size (push s v) <= size s + 1` is met by a model where every stack is the same value and every size is 0. The lemma `size (push empty v) = 1` then fails with `counterexample in the model 'flat'`, which reads as a bug in the lemma, not in the theory. | No. |
| **The model means what the theory's names say.** | The Lean model of `RealTrig` is proved with `rsin := Real.sin` and `rcos := Real.cos`, but the statement `piac --emit=lean` generates, and the receipt hashes, is `Nonempty RealTrig`: that *some* functions meet the axioms. That Pia's `sin` is close to Mathlib's `Real.sin` is in the proof script, not in anything the certificate records. A later proof could use other functions and still be accepted. | Consistency only. |
| **Implementations refine the model.** | Code reaches a theory through an abstraction function proved in the model's module (ADR 0036, "Refinement"). Nothing says which code claims to implement a theory, so nothing can say an operation was left out. | Where written by hand. |
| **Foreign implementations behave as the model says.** | An `extern`, BoringSSL, the OS's sockets, the C side of the embedded REPL ABI. | Integer `extern` contracts are run from 0.1.1 ([ADR 0093](0093-theory-case-spaces-covering-arrays-and-sampling.md)); theories over foreign code are not. |
| **Built-in models match the machine.** | `Target`'s `arm64_macos` says pages are 16384 bytes and cache lines 128; `x86_64_linux` says 4096 and 64. RC11's lowering tables are proved against hardware memory models (ADR 0052, steps 3 and 4) that are themselves claims about the hardware. The Apple GPU's f32 model was measured once by a litmus battery. | Target: never against a machine. GPU: once. Atomics: by the litmus battery, as it lands. |
| **The translations are right.** | Every proof goes through piac's encoding of Pia into SMT, and every Lean fact through `--emit=lean`. A wrong translation proves a different statement. | By hand-written examples. |
| **A trusted theory is consistent.** | A theory with no model in a `@trusted` file is checked for satisfiability once; `unknown` leaves it unchecked. | Partly, as ADR 0036 designed. |

The first row is a bug in what exists and is fixed now, as [#741](https://github.com/pia-language/pia-lang/issues/741) for 0.1.1. The rest is what this ADR designs for 0.2.0.

## Decision

A model is held to four questions, each answered by a check piac runs: is it **sound** (sections 1 and 2), is the theory **strong enough** (section 3), does the model **mean** what was intended (section 4), and do the implementations **refine** it (sections 5 to 7). The answers go in the trust report and the certificate (section 8).

### 1. Every carrier is inhabited

For each `let sort s = t` in a model, the model check adds the obligation that `t` has a value. Integer types and ranges, `bool`, and records and variants built from inhabited types with no refinement or invariant are inhabited by construction and cost nothing. Otherwise the solver is asked for a value meeting the type's refinements and invariant, and the value it finds is the type's **witness**, recorded with the model. A model can name its own with `@witness(e)` on the type. `unsat` is an error:

```
bad.pia:11:3: failed: the model 'empty' gives the sort 'Bad.s' a type with no values [the invariant of 'none' cannot hold: v > 200 && v < 100]
```

`unknown` is an error too, with the hint to name a witness. The same witness is what [ADR 0101](0101-property-based-tests.md)'s derived generators fall back to, so it is asked of every type with an invariant that a generator is derived for.

### 2. Every axiom can apply

For each axiom with a `requires`, the model check also proves that the `requires` can hold: it asks the solver for values of the model's types that make it true. If none exist, the axiom never applies, and it is an error that shows the `requires`:

```
t.pia:4:3: failed: the axiom 'T.a' can apply in the model 'm' [its requires never holds: f x > 10 && f x < 5]
```

An axiom whose `requires` cannot hold says nothing, so an axiom that is meant to say nothing is deleted. The found values are kept as the axiom's **instance**, which shows in `--verify-stats` and is a ready-made row for ADR 0093's `laws`.

A trusted theory, with no model, gets the same check against its axioms: for each axiom, are the other axioms together with its `requires` satisfiable? `unsat` is the same error, naming the axioms in the core.

As built (2026-12-24, #751): an axiom whose `ensures` is `false` is a denial. It says that its `requires` never holds, so a model that meets it has nowhere it applies, and it is not asked. For a theory with no model in Pia, the axiom asked about is left out of its own query for the same reason, and `unknown` is not an error, since the solver often cannot build a model of quantified axioms. In a model, `unknown` is an error.

*Every check in sections 1 to 4 is an error (Dean, 2026-12-01). Sections 1 and 2 catch a theory that is wrong, and have no opt-out. Sections 3 and 4 catch a theory that is weak or whose meaning is unrecorded. That is sometimes intended, as with `Lip`'s summary model, so each has a named opt-out, `@allow(trivial_model)` or `@allow(unpinned_model)`, written on the theory or model. Every opt-out is listed in the trust report, so a weak theory is a visible, reviewed choice.*

### 3. The theory says enough

**One-point models.** piac looks for a model of the theory in which every sort has exactly one element, which Z3 decides quickly by giving each sort a single value. If the axioms hold there, every value of every sort is equal as far as the theory can tell, and it is an error, `trivial_model`, that shows the one-point model. A theory that is meant to be that coarse says `@allow(trivial_model)`, and the trust report lists it. The check runs once per theory, at its definition.

**What must not follow.** A lemma proves what a theory must imply. A lemma marked `@refutable` states what it must *not* imply, and is proved by a model of the axioms in which its `ensures` is false:

<!-- untested: proposed syntax -->
```ocaml
@refutable
let lemma page_not_fixed : unit
  ensures Target.page_size = 4096
= ()
```

piac asks for a model of `Target`'s axioms where `page_size <> 4096` and reports `refuted, as intended: page_size = 16384`. If none exists, the theory says more than it should, which is an error. A `@refutable` lemma cannot be called. It is how a theory that is meant to be portable, as `Target` is across triples, or open, as a protocol theory is across conforming peers, keeps that property as it grows. The models already in scope are tried first, since one of them is often the counter-model.

As built (2026-12-24, #752): `@allow(trivial_model)` goes after the theory's name, `let theory Lip @allow(trivial_model) = sig`. `unknown` from the one-point search is listed in the trust report and is not an error; `unknown` for a `@refutable` lemma is one. An importer gets a theory without its `@refutable` lemmas. The migration rule asks the solver, through `piac --verify-only=<theory>`, since the syntax cannot tell. Four of the compiler's and library's own theories are allowed rather than fixed: `Memory`, `Tso` and `Armv8`, because an execution of one event is a consistent one and an axiom against it would be false, and `Pia.Scalar.Fold`, which states the shape of a fold for any step, over any element type.

### 4. A theory's intended model is part of what is proved

A model shows that the axioms can be met. The model that says what the theory *means* is a particular one, and it should be named where it is checked.

**Lean models name their terms.** A model proved in Lean states which Mathlib terms interpret the theory's functions:

<!-- untested: proposed syntax -->
```ocaml
let model reals : RealTrig = by lean TrigProofs.reals
  with rsin = "Real.sin", rcos = "Real.cos"
```

`piac --emit=lean` then generates `RealTrig.holds Real.sin Real.cos` with the other functions (`qval`, `norm2`) existentially quantified, rather than `Nonempty RealTrig`. The pinned terms are part of the statement, so they are part of its hash, the receipt and the certificate, and the trust report says `modelled by Real.sin, Real.cos (Mathlib <commit>)`. A Lean model with no pinned term proves only consistency, and is an error, `unpinned_model`, unless it says `@allow(unpinned_model)`, which the trust report lists. `Pia.Float.Trig` and `Pia.Float.Exp` move first. The change of statement makes their receipts stale, which is the receipts working as designed ([ADR 0061](0061-lean-proved-facts.md)); the Lean proofs change by one line each, since they already use these terms.

**Pia models can be the reference.** `@reference` on a model marks it as the theory's intended meaning, written as executable Pia. It changes nothing in a proof, since clients never see a model. It tells three things where to look: a reader, the documentation, which shows the reference model with the theory, and [ADR 0101](0101-property-based-tests.md), whose executable contracts use the reference model's definitions in place of the theory's abstract functions, so a property over a theory can be run, and whose walks use it as the oracle. A theory has at most one reference model.

As built (2026-12-25, #753): the statement is `RealTrig.holds Real.sin Real.cos`, where `holds` is generated beside the structure as `∃ m' : RealTrig, m'.rsin = rsin ∧ m'.rcos = rcos`, and the proof ends its value with `rfl` for each term. Sorts can be pinned too, and must be when a pinned function's type names one. All five of the library's Lean models pin their terms: `RealTrig`, `RealExp`, `Blocks`, `Assoc` and `Sorted`. A pinned term is checked to be one closed term, so it cannot end the statement and state another. The certificate records pins in format 8. `@reference` is recorded and reported; the executable contracts and walks that use it are ADR 0101's.

A summary model, like `Lip`'s `shapes`, is not a reference and should not be marked as one: the documentation then says that the theory means "the summary's bound", as ADR 0036 already asks.

### 5. Code that implements a theory says so

A type that implements a theory names it and its abstraction function:

<!-- untested: proposed syntax -->
```ocaml
let table = type { entries : buffer header; used : u32 } @refines(Hpack.Table, abs_table)
```

piac then lists, for each theory function that takes or returns the sort, the code function that implements it, found by name or given with `@implements(Hpack.Table.insert)`, and generates the commuting-square obligation from its contract: for `insert`, `abs_table (insert t h) = Hpack.Table.insert (abs_table t) h` under the theory's `requires`. A theory function with no implementation is an error, unless it is spec-only by design (`@spec_only` in the theory). The obligations are ordinary goals, proved in the implementing module where `abs_table` unfolds into the model, as ADR 0036's refinement already works; what is new is that the set of obligations is complete and is generated, not written by hand.

As built (2026-12-25, #754): the attributes name the sort and the theory's function, `@refines(Stack.stack, view)` and `@implements(Stack.push)`, and each square is a postcondition of the function that implements it, `'put' implements 'Stack.push'`, so callers can use it. A function that updates its argument is read over `old t` and the new `t`. One that returns `result t e` is held to the square in its `Ok` case only, and nothing is said of an `Err`. A theory function is matched by name only where the two can share one, in another file than the theory, since Pia has no shadowing. A false square over a record that holds the sort has no counterexample the solver finds from the axioms alone, so the type and the functions that implement the theory are also copied into its model, where a wrong one fails at once; where the model is another module's, the solver's search for a model of the axioms is bounded instead (#1732). The certificate records each function in format 9.

### 6. Foreign implementations are tested against the theory

Code that piac cannot prove, because it is C or the operating system or the hardware, can still claim to implement a theory, with `@refines` on the `extern` type or its wrapper. Its obligations cannot be proved, so they are tested: ADR 0093's `laws` instantiates the theory's axioms over the implementation, and [ADR 0101](0101-property-based-tests.md)'s `G.walk` drives sequences of operations and checks each commuting square after each step. Test results never make an obligation proved (ADR 0101, question 1); the trust report lists the obligation as trusted, with the tests that exercised it: how many cases, which seed, on which target, from which build.

In 0.2.0 this covers the BoringSSL wrapper's session states, the embedded REPL's C ABI, and nghttp2's HPACK table used as a reference for `Pia.Http2`.

*As built ([#757](https://github.com/pia-language/pia-lang/issues/757)).* `@refines` goes on the wrapper's type, a record of the C handle and the theory's value, and `@implements` on the wrappers. Their squares are proved, but only because each wrapper sets the theory's value by hand, so a function that reaches a foreign one, or whose proof uses an `assume`, is counted as trusted, with the names of what it rests on. `G.walk` tests it, and `G.laws` tests the axioms of a foreign model. `piac --test --trust-report` says after the run how many walks called each function, and which were called by none. The C is any that defines the externs. The BoringSSL, nghttp2 and embedded REPL wrappers do not exist yet, so each brings its walk when it lands; `tests/std/Inputs/foreign_stack.pia` is the pattern.

### 7. Built-in models and the translations are tested too

**Target conformance.** A test program per target, run in CI on both targets, reads what the machine reports (`sysconf(_SC_PAGESIZE)`, the alignment `malloc` gives over many sizes, the cache line from `sysctl` on macOS and `/sys/devices/system/cpu` on Linux, the vector width the CPU reports) and checks each value against that triple's model in `src/irgen/Target.pia`. A machine that disagrees fails the test, and the model or its axioms change.

**Memory and the GPU.** RC11's litmus battery (ADR 0052) runs each test as code on both targets as it lands, and its results count as conformance for the hardware memory models. The Apple GPU f32 litmus battery is kept as a test that runs on the iMac with the GPU demos, so the model is re-measured whenever the toolchain or macOS changes, not once.

*As built ([#755](https://github.com/pia-language/pia-lang/issues/755)).* `tests/target` compares every value of the target's model, and fails when `Target.pia` declares one that it does not check. `tests/memory/hardware` makes the litmus tests of `tests/memory` into one Pia function per thread and a table of what RC11, x86-TSO and Armv8 say of each outcome, and a C program runs them together. An outcome forbidden by RC11 or by the model of the machine fails the test; the frequency of an allowed one is printed. The race tests are left out, since a race has no outcome to look for. These two and the GPU's f32 battery (`tests/gpu:float_litmus_test`) are tagged `external` and `no-cache`, so every CI run measures again instead of reusing a result. The GPU battery runs on CI's macOS runners, which have a GPU, on each tested commit of `main`, rather than on the iMac.

**The translations.** For every spec function with an executable body in the library and `tests/lean`, three evaluations are compared on sampled inputs: the compiled Pia (ADR 0101's executable contracts), Z3's evaluation of piac's SMT encoding (the definitions asserted, then `(eval (f 3 7))`), and Lean's evaluation of `--emit=lean`'s definition (`#eval`, for definitions over `Int` and `Bool`). They must agree. A disagreement is a compiler bug in one of three translations, found without anyone writing a test. This is differential testing of the parts of piac that every proof trusts.

*As built ([#756](https://github.com/pia-language/pia-lang/issues/756)):* `tools/translations/compare.py` uses piac only through its command line. Z3's value is the counterexample to a lemma that says there is none, and a second lemma proves it is the only one, so what is compared is what goals are proved from, unfolding and facts included, not a separate evaluation. `translations_test` (`tools/translations/translations.bzl`) builds the three sides for a `pia_library`, and `tests/translations` lists the modules with the number of functions each has to compare. A function whose parameters cannot be drawn, whose result is not an integer or a `bool`, or whose value Z3 does not find in its budget is left out by name in the test's log.

### 8. The report and the certificate

`--trust-report` gains a section per theory:

```
theory 'RealTrig': modelled by 'reals' (lean, Real.sin, Real.cos, Mathlib 0df444a3); carriers inhabited; 8 axioms, each can apply
theory 'Stack': modelled by 'flat'; has a one-point model, allowed by @allow(trivial_model) at stack.pia:1:1
theory 'Hpack.Table': refined by 'Pia.Http2.Hpack.table' (proved, 4 operations); by 'Nghttp2.hd_table' (trusted; tested: 2,000 walks, seed 0x51c2, x86_64-linux and arm64-macos)
```

The certificate ([ADR 0024](0024-published-proof-certificates.md), [ADR 0073](0073-prover-identity-abi-version-and-advisories.md)) records the same: per model, its witnesses and axiom instances, its pinned terms, and per `@refines`, proved or trusted with its test evidence.

*As built (#757).* A build does not run tests, so evidence is a file: `piac --test --evidence=FILE` writes it when nothing fails, and `piac --evidence=FILE`, or a `pia_library`'s `evidence`, gives it to the trust report and the certificate (format 10). It names the SHA-256 of the source, and is refused for any other text, the piac and target that ran, and the SHA-256 of each foreign file linked. Several targets are not merged: a file is one run's.

### 9. Migration

Sections 1 and 2 reject source that piac accepts today: a model with an empty carrier, and an axiom that can never apply. Both are wrong programs, so their migration rule ([ADR 0073](0073-prover-identity-abi-version-and-advisories.md), [migrations.md](../migrations.md)) cannot rewrite them; it reports the model or axiom and the reason, so `piac migrate --check` finds them before an upgrade does. Sections 3 and 4 also reject source that piac accepts today: a theory with a one-point model, and a Lean model with no pinned term. These programs are not wrong, so their migration rule keeps them accepted by adding `@allow(trivial_model)` or `@allow(unpinned_model)` where it applies, which makes the old behaviour visible in the source and in the trust report. The library's own theories and Lean models are fixed in the PR that adds each check rather than allowed: `Pia.Float.Trig` and `Pia.Float.Exp` pin their terms, which makes their receipts stale, and their Lean proofs change by hand. Sections 5 and 7 add attributes and tests, and break nothing.

## Implementation steps

Each is one issue, labelled `release: 0.2.0` except the first, and one PR with its tests, its docs on pia-lang.dev (`verifier.md`'s theories section and `theories.md`) and its skills (`pia-contracts`, `pia-lean`, `pia-idioms` for the opt-outs).

1. **Inhabited carriers**, [#741](https://github.com/pia-language/pia-lang/issues/741), for 0.1.1, since it is a soundness hole: the obligation of section 1, witnesses, `@witness`.
2. **Axioms that can apply** ([#751](https://github.com/pia-language/pia-lang/issues/751)), for models and trusted theories (section 2), with the instances kept.
3. **`trivial_model` and `@refutable`** ([#752](https://github.com/pia-language/pia-lang/issues/752)) (section 3).
4. **Pinned Lean models** ([#753](https://github.com/pia-language/pia-lang/issues/753)) (section 4): `with f = "Term"`, the statement and certificate, the `unpinned_model` error and its `@allow`, `Pia.Float.Trig` and `Pia.Float.Exp` moved; and `@reference` on Pia models.
5. **`@refines` and `@implements`** ([#754](https://github.com/pia-language/pia-lang/issues/754)) (section 5): generated commuting squares, and the trust report's refinement lines.
6. **Target conformance and recurring litmus runs** ([#755](https://github.com/pia-language/pia-lang/issues/755)) (section 7).
7. **Differential tests of the translations** ([#756](https://github.com/pia-language/pia-lang/issues/756)) (section 7): compiled Pia, Z3's evaluation and Lean's on sampled inputs. Needs ADR 0101's step 1.
8. **Foreign implementations tested against their theory** ([#757](https://github.com/pia-language/pia-lang/issues/757)) (section 6), with test evidence in the trust report and the certificate. Needs ADR 0101's steps 3 and 7.

## Consequences

- The soundness hole of an empty carrier closes, and a model check can no longer be passed by a model with nothing in it.
- A theory is checked from both sides: lemmas say what it must imply, `@refutable` lemmas what it must not, and the one-point check says when it implies almost nothing.
- The meaning of a Lean-proved theory is recorded in its certificate, not only in a proof script, so "proved against Mathlib's `Real.sin`" is a checked statement.
- An implementation of a theory is complete or it is an error, and a foreign one is tested on every build against the same theory the Pia code is proved against.
- The facts the compiler itself assumes about the machine are tested on the machine, and the translations every proof depends on are tested against each other.
- More goals per theory: one per sort that is not inhabited by construction, one per axiom with a `requires`, one one-point search. Each is small and cached, and the proof benchmark shows their cost.

## Questions for Dean

1. **Tests and unproved goals** (shared with [ADR 0101](0101-property-based-tests.md)). Test evidence is recorded next to a trusted obligation, never in place of a proof (recommended).
2. **How strict.** Errors for an empty carrier and an axiom that cannot apply, warnings for a one-point model and an unpinned Lean model; or errors for all four; or all of them opt-in under a flag, like `--check-vacuity`.

## Answers (Dean, 2026-12-01)

1. Tests are evidence only, as recommended: a foreign implementation's obligations stay trusted, with their test results listed beside them (section 6).
2. Everything is an error. A one-point model and an unpinned Lean model fail the build like an empty carrier does, with `@allow(trivial_model)` and `@allow(unpinned_model)` as explicit opt-outs listed in the trust report (sections 2 to 4 and 9).

## Prior art

- Isabelle's Nitpick and Kodkod-based model finders, and Alloy: searching for small models and counter-models of a specification; Isabelle's `locale` interpretations, which require a witness that a locale's assumptions can be met.
- Lean and Coq: an inductive type or a structure is shown inhabited before it is used (`Inhabited`, `Nonempty`), and `#print axioms` lists what a theorem rests on.
- Why3's realisations of theories, and its warning when an axiomatised theory has not been realised; Event-B's refinement proof obligations, generated for every event, which section 5 follows.
- Vacuity checking in model checking (Beer, Ben-David, Eisner and Rodeh, 1997): a property that holds because its antecedent never does.
- Differential testing of compilers and verifiers: Csmith, and the testing of SMT solvers against each other.
