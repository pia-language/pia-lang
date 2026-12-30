# 104. Hardware attacks are theories: leakage, speculation and faults are modelled per target, programs are proved against them, mitigations are proved lowerings, and the final object is checked

Date: 2026-12-02

Status: Accepted (Dean, 2026-12-02, with his answers to its questions and his review, recorded under "Answers")

Builds on [ADR 0004](0004-strongest-guarantee-by-default.md) (the strongest guarantee by default), [ADR 0036](0036-library-theories.md) (theories), [ADR 0049](0049-targets-are-theories.md) (targets as models of `Pia.Target`, and the post-optimisation check of atomics), [ADR 0064](0064-distinct-types.md) (distinct types), [ADR 0065](0065-lowerings-written-in-pia.md) (`@lower`), [ADR 0068](0068-gpu-compute-through-spirv-and-metal.md) (a measured hardware model and its litmus battery), [ADR 0073](0073-prover-identity-abi-version-and-advisories.md) (advisories) and [ADR 0098](0098-optimising-from-proved-facts.md) (proved facts only). The survey and the design in full are in [docs/hardware-attacks.md](../hardware-attacks.md).

## Context

On a public post about Pia, people asked how Pia could mitigate hardware attacks such as Spectre, Meltdown and Rowhammer. The first answer given was that theories cannot stop hardware faults and can only shrink the attack surface. Dean disagreed (2026-12-02): compilers already ship mitigations for these attacks, and each mitigation rests on a fact about the hardware, so the mitigations can be modelled as theories and invariants and proved.

He is right, and Pia already does this for two hardware behaviours. The Apple GPU's float model states that subnormals may flush to zero, and a litmus battery measures it (ADR 0068, section 7). Each target's hardware memory model is a theory the atomics lowering is proved against, and the final IR is checked after optimisation so that LLVM cannot undo the proof (ADR 0049, section 4).

The survey in [docs/hardware-attacks.md](../hardware-attacks.md#what-compilers-ship) finds two things true of every mitigation compilers ship for Spectre v1 and v2, straight-line speculation, timing leaks, MDS and data memory-dependent prefetchers:

1. **Each rests on a stated hardware fact**: a select is not predicted on its value, a barrier stops speculation, an instruction is on the vendor's data-independent timing list, the predictor cannot be trained across contexts on this CPU and microcode.
2. **Each is a flag whose effect is trusted**, and later passes can undo it: LLVM turns branchless selects into branches (which is why `llvm.ct.select` is under review), deletes stores that zero a dead key, and drops fences.

Rowhammer differs. Compilers ship almost nothing for it, because it is a fault rather than a leak. Its defences are placement (ZebRAM, CATT, GuardION), detection (ANVIL) and the DRAM and memory controller (TRR, ECC).

## Decision

### 1. Two theories describe what the machine does that the honest model leaves out

- **`Pia.Leak`** gives each operation its observation on a target: a branch leaks its condition, a load or store its address, and an instruction outside the target's data-independent set its operands. **`Pia.Speculation`** extends it: a conditional branch may go either way for a bounded window, a speculated path observes like a committed one, and a barrier, a select on a value, or a data dependence on the resolved condition ends the window for what follows.
- **`Pia.Fault`** lets a load from an exposed region return the stored word with up to `k` bits flipped.

Each target model of `Pia.Target` gains what these theories need: the data-independent instruction set (Arm DIT, Intel DOIT), whether DIT also stops the data memory-dependent prefetcher (true for the M3, false for M1 and M2), which selects are not predicted, the speculation barriers, and whether the CPU's indirect predictor and return predictor are isolated. Every fact is measured (Dean, 2026-12-02, question 2). It comes from a battery run on each core, as the GPU float model comes from its litmus battery, or from the environment of the machine it runs on (section 6), and never from a vendor's word alone. A vendor's list (Arm DIT, Intel DOIT) only nominates the candidates a battery tests. The trust report lists every fact a program used, with the battery and the hardware that measured it.

The batteries are these:

- **Timing.** Each candidate instruction runs on operand classes chosen to provoke variation: zeros, ones, all bits set, single bits at each position, subnormals and special values for floats, and random words, under the dudect method (Welch's t-test between classes, with cycle counters and the core pinned). An instruction joins the data-independent set only when no class differs at the stated confidence, over a stated number of runs, with DIT or DOIT set as the model requires. The model records both numbers, so a fact about timing is as strong as its measurement says and no stronger.
- **Speculation.** Litmus programs try to leak through each claimed barrier and unpredicted select: a Spectre v1 gadget guarded by the select or barrier must show no cache signal, while the same gadget behind a plain branch must show one, which proves the battery can see a leak on that core.
- **Prefetchers.** A GoFetch-style test shows whether DIT or DOIT stops the data memory-dependent prefetcher on each core.
- **Predictors.** Branch-target and return-injection tests across contexts show whether the indirect and return predictors are isolated.

A fact no battery has measured on any core is in no model, so code that needs it does not compile. One that was measured on other cores of the architecture holds of the core a program runs on only as an assumption: piac builds the code, and the trust report lists the assumption and names the cores that were measured (Dean, 2026-12-30; before that, this section refused the code). Refusing would keep code that handles secrets from building for a Mac until one had been measured.

### 2. A secret is a distinct type, and constant time follows from what it derives

`Pia.Leak` defines `secret t` as a distinct type over `t` that derives only the operations every target computes in data-independent time. Because a distinct type inherits nothing (ADR 0064), a secret cannot be a branch condition, an index or a divisor without a type error, and comparisons return `secret bool`. Branchless choice is `select`, an ordinary Pia function whose body is its specification and whose `@lower` gives the target's constant-time form, proved to refine it (ADR 0065). No keyword is added and no builtin.

Making a secret public is `reveal`, whose caller says what it releases in a `tells` clause, proved by comparing two runs and listed in the trust report ([notes on step 4](#notes-on-what-a-reveal-tells-2026-12-30)). Nothing else turns a secret into a public value.

The type rules give architectural constant time for the Pia program. Programs that need more than types allow, such as a branch on a secret whose two arms make the same observations, prove noninterference directly: two copies of the function run on equal public inputs, and their observation traces are proved equal (self-composition, as ct-verif does).

### 3. The final object is checked against the theory

After optimisation, piac follows secret values through the machine code of every function that touches one, from parameters and secret buffers, and a secret that reaches a branch, an address or an instruction outside the target's data-independent set is a compile error. On arm64, every such function sets `PSTATE.DIT` on entry and restores it on return.

The same check covers erasure and barriers. A `secret` buffer's drop overwrites it, and the overwrite must still be in the object. Registers holding secrets are cleared on return. Every `ret` and indirect branch is followed by the target's straight-line speculation barrier. A failed check is a compile error, as a reordered atomic is under ADR 0049, so LLVM cannot remove a mitigation that the proof assumed.

### 4. Spectre v1 is a goal about where facts come from

The verifier classifies each in-bounds fact as **stable**, true on every speculated path (from types, or from data such as a mask, `min` or a select), or **control-derived**, true only because a branch went one way. A load in bounds only by a control-derived fact is a transient source. The goal is that no transient source reaches a transmitter (a load or store address, a branch condition, or the operand of an instruction outside the data-independent set) before the branches it depends on resolve.

Where the goal fails, piac protects the flow at the cheapest cut, as Blade does: it masks the index or the loaded value with the target's unpredicted select (`csel` and `CSDB` on arm64, `cmov` on x86_64), and uses a fence only where no mask fits. Each protection is a `@lower` of a Pia identity function, so the program means the same with and without it, and the lowering is proved against the target's statement that the select is not predicted. Which `requires` a caller meets stably is computed at each call and published in the interface, as purity is (ADR 0069).

This is opt-in, for sensitive workloads (Dean, 2026-12-02, revising his answer to question 1 after seeing the cost). A program asks for it in one of two ways. `@harden(spectre)` on a function or a module protects that code and everything it calls, and is recorded in the certificate, so an importer can require it. `piac --harden=spectre` protects the whole build. Code that touches a `secret` (section 2) is always protected, because declaring a value secret is itself the opt-in (Dean, 2026-12-02). Everything else is compiled as today, and `piac --trust-report` says which functions were built without the protection. This is a deliberate exception to [ADR 0004](0004-strongest-guarantee-by-default.md). The guarantee is fully available, but it isn't the default, because its cost falls on every program while the attack matters only where an attacker shares the process or the machine with secrets.

### 5. Indirect branches are devirtualised by proof, and the rest are lowered by the target's model

Calls through a function reference or a box descriptor whose targets the proof knows are lowered as compares and direct calls. The rest get a retpoline, or a plain indirect call where the model says the CPU isolates its predictor, with BTI or IBT landing pads on every address-taken function and authenticated returns on arm64. Returns are thunks where the model says the CPU predicts returns from the branch target buffer. The type system already proves an indirect call reaches a function of its arrow type, so the landing pads are a hardware backstop to a proved policy.

### 6. Environment facts are inspectable at compile time, a run-time refusal is explicit and opt-in, and broken hardware facts are revoked by advisories

Meltdown, L1TF, MDS, speculative store bypass and the prefetcher switches are mitigated by the kernel and microcode. Each is an environment fact in the target model. piac never injects code that checks one at run time, and never adds a static initializer that can refuse to run. A start-up check that the compiler adds by itself would put a cost and a failure mode into every program that never asked for it, and would let an attacker who can change what the check reads, such as a container's view of `/sys`, stop the program from starting. So it would be one more way to deny service (Dean, 2026-12-02).

What a program relies on is visible at compile time instead:

- The certificate lists every environment fact the module's proofs used, and every function built with `@harden(spectre)` or `--harden=spectre` (section 4), the straight-line speculation barriers, retpolines and landing pads it carries, and the hardware facts their lowerings were proved against. `piac --trust-report` prints the same list.
- `pia-cert check` compares a certificate's environment facts with a machine before deployment, reading the same files the kernel publishes (`/sys/devices/system/cpu/vulnerabilities/` on Linux), so the check runs once on the host, outside the program, and costs the program nothing.

A program that wants to refuse to run on a machine without a mitigation says so in its own code, by calling `Pia.Hw.require` with the facts it needs, wherever it chooses, usually at the top of `main`. It is an ordinary function call, so it is in the source, it has a cost bound ([ADR 0062](0062-cost-bounds-in-contracts.md)) like any other function, and it is listed in the trust report as a run-time check. Nothing else makes a Pia program refuse to run.

ADR 0073's advisories gain a second kind: a hardware fact, with the CPUs and microcode revisions it no longer holds on. Branch History Injection would have been one, revoking eIBRS isolation. A certificate whose proofs used a revoked fact stops verifying until the module is rebuilt against the new model.

### 7. Rowhammer is a fault model, and placement is a proved allocator over a measured DRAM model

Programs that keep data in exposed regions can be proved correct under `Pia.Fault`: a structure with a checksum, a MAC or a duplicate returns the stored value or a `corrupted` error, never a wrong value. This is portable and holds on any machine whose flips the model bounds.

Placement comes later, on Linux only (Dean, 2026-12-02, question 3). A battery measures how physical addresses map to DRAM rows and how far a disturbance reaches, as DRAMA did, giving a model of a `Pia.Dram` theory. A guard-row allocator over 1 GiB huge pages refines the freeing allocators' block theory (ADR 0100) and proves every live block has only guard rows within the disturbance distance. It is `@target(x86_64_linux)` and lists the measured mapping as trusted.

### 8. Build order

1. `Pia.Leak` and `secret t` as a library, with `select` and `reveal`, its type rules from derives, and tests in `tests/verify/secret_*.pia`. No compiler change beyond what derives already do.
2. The timing, speculation, prefetcher and predictor batteries, the target models' measured data-independent sets, DIT on arm64, and lowering lemmas for every derived secret operation.
3. The post-optimisation object check for secrets, erasure and register clearing.
4. Self-composition goals for noninterference beyond the types.
5. `Pia.Speculation`: stable and control-derived facts in the verifier, transient sources and transmitters, cut placement, the protecting lowerings, and stability in interfaces. `@harden(spectre)` and `--harden=spectre`. The proof benchmark and the codegen benchmarks measure its cost with the protection on.
6. Indirect branches: devirtualisation by proof, landing pads, retpolines and return thunks by model, and the straight-line speculation barrier check.
7. Environment facts in certificates and the trust report, `pia-cert check` against a host, the opt-in `Pia.Hw.require`, and hardware advisories.
8. `Pia.Fault` and integrity proofs for checksummed and duplicated structures.
9. The DRAM battery, `Pia.Dram` and the guard-row allocator on Linux.

Each step is its own pull request and updates the public docs and the skill pack. The theories go in [docs/theories.md](../theories.md) as each is built.

## Answers (Dean)

1. **Spectre v1 protection:** opt-in for sensitive workloads, through `@harden(spectre)` or `--harden=spectre`, and always on for code that touches a secret (2026-12-02). Dean first chose all code by default, and revised it after the cost measurements below, which showed up to 22% on the benchmarks when every load is hardened.
2. **Sources of hardware facts:** measured facts only (2026-12-02). Vendor lists nominate candidates; batteries decide (section 1).
3. **Rowhammer:** the fault model and integrity proofs first; the guard-row allocator later, on Linux only, after the freeing allocators land (2026-12-02).
4. **CPUs nobody has measured** (2026-12-30): code that handles secrets builds for them, and what was measured elsewhere is listed as trusted (section 1).
5. **Order of the steps** (2026-12-30): 0.3.0 ships steps 1 to 3 without Spectre protection for code that touches a secret. That comes in the next minor release after it ([#2378](https://github.com/pia-language/pia-lang/issues/2378)), and until then the docs say it is missing. Proofs that compare two runs (step 4) are built for what a function reveals ([#2379](https://github.com/pia-language/pia-lang/issues/2379)).
6. **Run-time refusals** (2026-12-02, on review): any check that can stop a program from running is explicit and opt-in, and what the program relies on is inspectable at compile time. No static initializer is injected, since that would be a bottleneck and a way to deny service (section 6).

## Questions for Dean

1. **Spectre v1 protection by default for all code, or only for code that touches secrets?** Recommendation: all code, with the minimal cut of section 4, because an attacker reads secrets through gadgets in code that never names them. Opting out is an explicit attribute naming the attack, listed in the trust report. Its cost is measured on the benchmarks first (step 5).
2. **Which sources may a hardware fact come from?** Recommendation: a vendor's published list (DIT, DOIT, the unpredicted select) is accepted as a model, checked by a battery where a battery can observe it, and listed as trusted with its source. Requiring every fact to be measured would leave constant time without a model, because timing measurements cannot prove that an instruction never varies.
3. **Rowhammer placement now or later?** Recommendation: build the fault model and integrity proofs (step 8) first, since they hold on every target, and the guard-row allocator after the freeing allocators land, on Linux only, because macOS gives no control of physical placement.

## Cost

Measured on 2026-12-02 in a cloud x86_64 VM (Intel Xeon at 2.3 GHz, 4 cores), on the codegen benchmarks' Pia programs: piac's optimised LLVM IR, compiled by clang 18 at `-O2 -march=x86-64-v3` with and without each LLVM mitigation. Instructions are cachegrind counts on each problem's smaller input. Wall times are medians of five runs on the full input, and the VM is noisy, so they are only indicative.

| Mitigation, applied everywhere | nqueen | nsieve | matmul | base64 |
| --- | --- | --- | --- | --- |
| Speculative load hardening, instructions | +41.6% | +51.2% | +30.9% | +39.2% |
| Speculative load hardening, wall time | +23% | +22% | within noise | 4.3x |
| `lfence` after every load (`-mlvi-hardening`), wall time | +51% | within noise | +67% | 20x |
| Straight-line speculation barriers, instructions | 0 | 0 | 0 | 0 |
| Retpolines, instructions | 0 | 0 | 0 | 0 |

Hardening every load is the upper bound for section 4, and a fence after every load is the worst case. Section 4 protects only loads whose bound is control-derived and whose value reaches a transmitter, and it masks with a select rather than a fence. Blade reports under 20% even when it protects with fences, on cryptographic code, which is dense with such flows. matmul, whose loads feed only arithmetic, shows what most numeric Pia code should pay, which is nothing. base64's table lookups are the case that needs a mask on each lookup. These per-site costs are estimates until step 5 is built and measured on the codegen benchmarks and the stories15M speed gate. Straight-line speculation barriers are never executed, and retpolines cost only at indirect calls, and these benchmarks have none.

Build time: clang's code generation took the same time with and without speculative load hardening (from 0.02 s for nqueen to 0.20 s for base64), beside piac's whole build of 0.3 s for nqueen to 44 s for base64, which is mostly proofs. The new build-time work is the provenance check of section 4, the post-optimisation object check of section 3, which is linear in the code it scans, and self-composition goals, which roughly double the proof cost of the functions that opt into them. Reading Linux's 19 vulnerability files took 2.6 ms, which `pia-cert check` spends once per host, and a program spends only if it calls `Pia.Hw.require`. Measured facts cost nothing per build, because the batteries run per core, not per program.

## Consequences

- A proof that code is constant time covers the instructions the CPU runs and the paths it speculates, and a proof about a checksummed structure covers a machine that flips bits. What the proofs trust is the model of each machine, and every fact in it is named with its source in the trust report.
- No new keywords and no new builtins: `secret`, `select`, `reveal` and the protections are Pia functions and types with `@lower`.
- The post-optimisation check grows from atomics to secrets, erasure, register clearing and barriers, and needs a machine-code reader built on LLVM's MC layer.
- Speculation protection costs run time where it is asked for and the cut is not empty. Code that does not ask for it pays nothing. The cost is measured on every pull request (ADR 0099) and appears in the codegen benchmarks beside the build times.
- Hardware advisories make certificates age with the hardware, which is the honest outcome when a published mitigation is broken.
- Placement against Rowhammer is Linux-only, and detection (ANVIL) is out of scope.

## Notes from step 1 (2026-12-28)

`Pia.Leak` is built, with `secret t` over `bool`, `u8`, `u16`, `u32` and `u64` (#2242). Three things differ from the design above:

- **A secret is a record marked `@secret`, not a distinct type.** A distinct type unwraps by applying its base type, `u8 s`, and any module may write that, so it would have kept no secret. `@secret` on a record says that only the module that defines it may read its fields in code. Contracts and ghost code read them, `s.raw`, at every `t`. It is an attribute on a type, beside `@sealed`, and no keyword.
- **The type names its ways out**, `@secret(reveal, reveal_all)`, and the trust report lists each call of one with the expression it releases. A module may define a secret type of its own the same way.
- **Its operators are functions, not derives.** An operator on a record now finds the function of the type's module that is named for the operator and the type, such as `bxor_secret`, among its overloads. This works for every generic type.

`select` masks, and its mask goes through `barrier`, an empty piece of assembly that LLVM cannot see into. That is a trusted `@lower`. A `cast` between public and secret elements needs a `@trusted` module, since one memory would be both. No secret can be passed to a C function.

What compiled code does with a secret is not checked until step 3, so until then these are rules about the Pia program.

## Notes from step 3 (2026-12-28)

The check of the object is built for x86-64 and arm64, before the battery of step 2, because it needs no measurement to refuse a branch, an address or a division (#2242). `src/codegen/SecretCheck.h` says how it works. What differs from section 3:

- **It reads LLVM's machine instructions just before they are printed, not the object through the MC layer.** Nothing changes the code after that, and there registers, stack slots and calls are still known for what they are. It is where stack bounds are checked too (ADR 0119).
- **A secret is marked where code reads it, not where it enters.** Each read of a `@secret` field becomes a call that the optimiser cannot see into but can still vectorise, and that ends as an empty piece of assembly. So nothing has to be assumed of a parameter or of memory: a value that is only moved needs no mark, and whoever computes with one has read it.
- **A secret's own module is followed as well.** What it reads has a plain type, so IRGen tracks it between the module's functions and refuses to let it leave as a public value.
- **The instruction set is a list of what is refused** (divisions, square roots, `pdep` and `pext`) until step 2 measures what may be allowed. The docs say so.
- **A ThinLTO link is refused** for a module that reads secrets, and so is a secret on the GPU, since piac does not make that machine code itself.

## Notes from step 2 (2026-12-28)

The timing battery is `tools/timing`, and `src/codegen/SecretCheck.cpp` allows a secret only what it measured (#2242). What differs from section 1:

- **The set is of instructions, not of lowerings.** A lowering's MLIR says little about what LLVM picks, so the check asks of each machine instruction that reads a secret whether the battery ran it. An instruction is known by its mnemonic and the kind of registers it is on, and counts as the same when each form that was timed is.
- **One table for each architecture, not one for each core.** `tools/timing/measured.json` has a run of each CPU. An instruction that differed on any of them is refused on all, and one that none ran is too. The trust report names the CPUs, since the one a program runs on may be another.
- **A division joins no set though a CPU showed no difference.** Neither vendor nominates it, and other CPUs are known to differ.
- **Data-independent timing goes on around a function's code, not in it.** The function that callers know switches it on and calls the code, since only a call keeps instructions from moving across the switch. The code calls that of others itself, and a caller that has it on already pays for reading the state alone. Stack bounds count both frames. A target whose CPU may lack it, such as `generic`, does not get it, and the trust report says so.
- **The prefetcher, speculation and predictor batteries are not built.** They come with the theories that use them.

## Notes on erasure (2026-12-28)

The erasure half of section 3 is built for x86-64 and arm64 (#2242). `src/codegen/Erase.h` says how. What differs from the design:

- **A function erases, not a drop.** A secret in a register, a spill or a local array has no drop to hang the store on, so a function whose code holds a secret clears every register it used and its whole frame before each return. IRGen says which functions those are from their types.
- **The heap erases at the cast.** An allocator takes a buffer of any type back as bytes, so the cast from secrets to bytes overwrites them. No allocator has code for it, and one that a user writes gets it too. The functions that `@secret(...)` names publish a buffer by such a cast, so theirs keeps the bytes.
- **A box puts a secret object out of line**, whatever its size. In the box's own words it would be copied by functions whose types do not say that they hold a secret.
- **Clearing the frame runs right after the epilogues are made.** Later passes mix the epilogue with the last loads of the function, and clearing after them wiped a frame that a result was still to be read from.
- **A secret kept in a register over a call** is refused when the callee does not clear what it saves. The code generator is told that such a callee keeps no registers, so the case does not come up in practice.

## Notes on what a reveal tells (2026-12-30)

Step 4 is built for the values a program makes public ([#2379](https://github.com/pia-language/pia-lang/issues/2379)). What differs from section 2:

- **The two runs compare what is revealed, not every instruction.** The check of the object already holds each instruction, branch and address to be the same whatever the secrets are, and it does so on the code that runs. What it cannot see is whether a value made public on purpose says too much, so that is what the proof is about.
- **A clause, `tells e`, on the function.** It is a contextual keyword, as `costs` is. Without one a function tells nothing, which is the strongest guarantee by default ([ADR 0004](0004-strongest-guarantee-by-default.md)). An overrun is a failed goal with both runs in its counterexample, and is accepted as any other is, with `--allow-unproved`.
- **The second run is made of the first one's facts.** For each call that tells something, the goal takes a copy of the path to it with every value that depends on a secret renamed, assumes that the public values and the clauses agree, and proves that what the callee tells agrees. A loop is known by its invariants and a call by its contract in each copy, so a value neither describes is different in each.
- **`tells [e for i < n]` is a buffer** told element by element, as a ciphertext is.
- **The trust report lists the clauses, not the calls of `reveal`.** A call is now proved to say no more than the clause does, so what is left to trust is that the clause is acceptable.
- **A branch on a secret whose arms make the same observations is still refused**, by the check of the object. No code has needed one.
