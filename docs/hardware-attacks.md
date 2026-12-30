# Hardware attacks as theories

A proof in Pia is a proof about a machine, and until now the machine has been an honest one: a branch goes the way its condition says, a load returns what the last store wrote, and an instruction takes as long as it takes. Real machines break all three. Spectre runs code down the wrong side of a branch and leaves its footprints in the cache. Timing differences between `div` instructions, or between a cache hit and a miss, leak whatever chose them. Rowhammer flips bits in a row of DRAM that nobody wrote, by reading its neighbours fast enough.

None of that is out of reach. Pia already proves programs against machines that misbehave in stated ways: the Apple GPU's float model says a subnormal may read as zero, and the litmus battery measures that it does ([ADR 0068](adr/0068-gpu-compute-through-spirv-and-metal.md), section 7). x86_64 and arm64 reorder memory differently, and each target's hardware memory model is a theory the atomics lowering is proved against ([ADR 0049](adr/0049-targets-are-theories.md), section 4). A hardware attack is the same kind of fact. It is a behaviour of the machine that the honest model leaves out, and once it is written down as a theory, a program can be proved safe against it, and a lowering can be proved to put the mitigation where the theory says it is needed.

This page surveys what compilers ship today against each attack, what each mitigation guarantees and where it stops, and how each one becomes a theory and a set of goals in Pia. [ADR 0104](adr/0104-hardware-attacks-are-theories.md) records the decisions and the build order.

## What compilers ship

| Attack | What compilers ship | What it rests on |
| --- | --- | --- |
| Spectre v1, bounds check bypass (2018) | `lfence` after bounds checks (MSVC `/Qspectre`, ICC); index masking (Linux `array_index_nospec`, V8, WebKit); speculative load hardening, which masks every load's address or result with a predicate carried in a register (LLVM `-mspeculative-load-hardening`); GCC's `__builtin_speculation_safe_value`; Arm's `CSDB` after a conditional select | A conditional move or select is not predicted on the value (Intel's guidance for `cmov`; Arm's for `csel` followed by `CSDB`), and `lfence` waits for earlier instructions to complete |
| Spectre v2, branch target injection (2018) | Retpolines (`-mretpoline`, GCC `-mindirect-branch=thunk`); IBRS, eIBRS and IBPB from microcode and the kernel; indirect branch tracking (Intel CET IBT, Arm BTI: `-fcf-protection=branch`, `-mbranch-protection=bti`); return thunks for Retbleed (`-mfunction-return=thunk-extern`) | The predictor cannot be steered from another context, or the branch is not an indirect branch at all. Branch History Injection (2022) and later attacks broke eIBRS, so each fact holds for a CPU and a microcode revision |
| Straight-line speculation (2020) | A speculation barrier after every `ret` and indirect jump: `-mharden-sls=all` in Clang and GCC, `int3` on x86, `sb` or `dsb; isb` on arm64 | The CPU does not execute past the barrier |
| Speculative store bypass, Spectre v4 (2018) | SSBD, set per thread by the kernel (`prctl(PR_SET_SPECULATION_CTRL)` on Linux); `lfence` between a store and a dependent load | The kernel set it, which is an environment fact |
| Meltdown, L1TF, MDS, LVI (2018 to 2020) | Fixed mostly outside the compiler: KPTI, flushing the L1 and the CPU's buffers (`VERW`) on context switches, microcode. For SGX enclaves, `lfence` after every load (`-mlvi-hardening`) | The OS and microcode, which Linux reports in `/sys/devices/system/cpu/vulnerabilities/` |
| Timing leaks of secrets | Constant-time languages and checkers: Jasmin, FaCT, CT-Wasm, HACL\* and Vale (verified constant-time), ct-verif, Binsec/Rel. Clearing registers on return (`-fzero-call-used-regs`). An `llvm.ct.select` intrinsic and Clang's `__builtin_ct_select` are under review in LLVM (2025 and 2026) because optimisers turn branchless code back into branches | Which instructions take the same time on every operand: Intel's DOIT list and the Arm DIT list, switched on with Intel's DOITM and Arm's `PSTATE.DIT` |
| Speculative constant time (2020 to 2024) | Pitchfork; Blade, which puts the fewest fences or masks on every flow from a speculative load to a leak; Jasmin's selective SLH, a type system with `protect`; Serberus | A speculative semantics with a bounded window and the barriers above |
| Data memory-dependent prefetchers (GoFetch, 2024) | Set DIT on Apple M3 or DOIT on Raptor Lake around secret work, which switches the prefetcher off; no switch exists on M1 or M2 | A measured fact about each core |
| Rowhammer (2014) and Half-Double (2021) | Almost nothing in compilers. Defences are in DRAM (TRR, which TRRespass bypassed), the memory controller (ECC), the OS (ANVIL detects hammering from performance counters; CATT and GuardION separate kernel and user memory by guard rows) and in placement (ZebRAM keeps data only in alternate rows and uses the rest as swap) | The DRAM's row layout and how far a disturbance reaches, which are measured per module |

Two things stand out. Every mitigation in the table is a fact about the hardware, and every one of them can be undone later in the build: LLVM can turn a select back into a branch, delete the store that zeroes a key because nothing reads it, or drop a fence it judges redundant. Compilers ship flags, and the flags are trusted. Pia can do better on both, by stating the hardware fact as a theory that names its source, and by checking the final object against it, as it already does for atomics after optimisation.

## The attacker and the observation

Every attack in the table is one observation of the program that the honest model does not count. Spectre and timing attacks observe which cache lines were touched, which branches were taken and how long instructions took, including the ones that ran speculatively and were thrown away. Rowhammer changes what a later load returns. So two theories cover the table:

- **`Pia.Leak`** gives each operation the *observation* it makes on a target: a branch leaks its condition, a load or store leaks its address, an instruction outside the target's data-independent set leaks its operands, and speculation leaks the same things along paths that never commit.
- **`Pia.Fault`** lets a load return a value that differs from the last store in a bounded way: up to `k` bits of a word, in a region the model names.

A program is then proved against them, and the claims are the usual ones of the literature, made into goals.

## Secrets and constant time

The strongest claim for a secret is noninterference over the observation trace: two runs that agree on public inputs make the same observations, whatever the secrets are. Proved per program, that is the property ct-verif and Binsec/Rel check, by running two copies of the program side by side. Jasmin and FaCT get most of it more cheaply from types, by never letting a secret reach a branch, an address or a variable-time instruction, and Pia can do the same with what it already has.

`Pia.Leak` has that type rule today. `secret t` is a record marked `@secret`, whose field only `Pia.Leak`'s own code may read, so an `if` on a secret, an index by one and a division by one are type errors, and a comparison of two secrets gives a `secret bool`. Contracts do read it, so results are proved as usual:

<!-- untested: needs Pia.Leak's interface artifact; tests/std/leak.pia and leak_tag.pia prove these functions -->
```ocaml
import Pia.Leak.Leak { secret, hide_all, reveal, same_bytes, select, less }

let largest (a : secret u32) (b : secret u32) : secret u32
  ensures result.raw = (if a.raw < b.raw then b.raw else a.raw)
= select (less a b) b a                 \ a mask, not a branch

let tag_ok (tag : [u8]) (want : [secret u8]) : bool
  requires len tag = 16 && len want = 16
  ensures result <==> forall (i in 0 .. 16). tag.[i] = want.[i].raw
  tells forall (i in 0 .. 16). tag.[i] = want.[i].raw
= reveal (same_bytes (hide_all tag) want)
\ `while i < 16 && tag.[i] = want.[i]` is a type error
```

Making a secret public again is a policy: a MAC that verified may say so, a password check may not say where it failed. So `reveal` is a function in `Pia.Leak`, the function that calls it [says what it may tell](#what-a-reveal-tells), and piac proves that it tells no more.

The type rules hold of the Pia program, and LLVM sees something else. So the theory's observations are checked again, on the object and against a measured instruction set:

1. **An instruction may have a secret for an operand only if it was measured.** The Arm DIT and Intel DOIT lists nominate candidates, and a [timing battery](https://github.com/pia-language/pia-lang/tree/main/tools/timing) runs each one, in each form that compiled code uses, over operands chosen to provoke a difference: zeros, ones, all bits set, single bits, small numbers and random words. It is dudect's method, with a statistical test between the classes and two controls that show the battery can see a difference of one addition and sees none where there is none. An instruction that some operand slowed, on any CPU measured, is refused, and so is one that nobody has measured, such as an addition of floats. On arm64 the measurement counts with data-independent timing on, so where the CPU has it (`--cpu=neoverse-v1`, or any Apple one) a function that touches a secret switches `PSTATE.DIT` on, unless its caller has, and back.
2. **The object is checked after optimisation.** piac follows each secret through the final machine code, on x86-64 and arm64: from where code reads it, through registers, flags and stack slots. One that reaches a branch, an address, a division, a library routine or an instruction outside the measured set is a compile error. This is translation validation of the property, so a select that LLVM turned into a branch fails the build instead of shipping. It runs on every object piac makes, at every `-O` level, in `piac --link` after inlining across modules, and in the REPL.

The second is what holds a secret's own module to the rule, since the types let that module read the field:

<!-- example: early.pia -->
```ocaml
module Early : Early

interface Early = sig
  let byte : type
  let same_tag : (a : [byte; 16]) -> (b : [byte; 16]) -> byte
end

let byte = type { raw : u8 } @secret

let same_tag (a : [byte; 16]) (b : [byte; 16]) : byte
= let i : mutable usize = 0 in
  while i < 16 && a.[i].raw = b.[i].raw
    invariant i <= 16
    decreases 16 - i
  do i <- i + 1 done;
  { raw = if i = 16 then 1 else 0 }
```

```console
$ piac --emit=obj -g --target=aarch64-unknown-linux-gnu -o early.o early.pia
piac: early.pia:12:3: the compiled code of 'Early.same_tag' branches on a secret (bcc), which its time would tell (ADR 0104)
```

What was read from a secret has a plain type in its module, so piac also follows it through that module's functions, and makes it an error to return it, store it where others read it, pass it to code of another module or to C, or keep it in a generator's frame. The functions that `@secret(...)` names are the exception. A `@trusted` module may still `cast` a secret buffer to a public one, as `reveal_all` does.

A measurement is of the CPUs that were there, and a program may run on another. So `--trust-report` names them for every module that works on secrets:

```text
tag.pia:10:23: trusted: that no instruction's time shows a secret on the CPU this runs on, as on those measured: ... (ADR 0104, section 1)
```

Three limits are worth knowing. Finding no difference says only that one is smaller than the battery would have seen, which is under a tenth of a clock tick for each instruction and which the measurements record. The default arm64 CPU on Linux, `generic`, may not have data-independent timing, so nothing switches it on there, and the trust report says that too. And code for the GPU is not checked, so using a secret there is an error, as is LLVM bitcode for a ThinLTO link of a module that reads secrets, because another tool would make its machine code; `piac --link` checks what it makes.

### What a reveal tells

A function that makes something of a secret public says what, in a `tells` clause. piac proves that this is all it says, by comparing two runs of the function: whatever the secrets are in each, if the runs are given the same public values and agree on every `tells`, then they reveal the same. `tag_ok` above may tell whether the tags are equal. A version that finds the first byte that differs, without a branch, would pass every check of the machine code, and still help someone guess a tag byte by byte. Its clause catches it, and the counterexample shows what the two runs told:

```text
leak_tells.pia:24:3: failed: 'Pia.Leak.reveal<usize>' tells no more than this function's 'tells'
  counterexample: len tag.raw = 16, len want.raw = 16, what one run tells = 2, what another tells = 1
```

Here is the same with a secret type of the file's own, whose way out is `open_key`:

<!-- example: tells.pia -->
<!-- expect: fail -->
```ocaml
let key = type { raw : u32 } @secret(open_key)

let open_key (k : key) : u32
  tells k
= k.raw

\ One bit of a key.
let parity (k : key) : u32
  tells k.raw & 1
= open_key { raw = k.raw & 1 }

let more (k : key) : u32
  tells k.raw & 1
= open_key k

let silent (k : key) : u32 = parity k
```

```console
$ piac --verify tells.pia
tells.pia:3:1: proved: what it makes public is no more than its 'tells' [presburger]
tells.pia:10:26: proved: '&' does not overflow u32 [intervals]
tells.pia:10:3: proved: 'open_key' tells no more than this function's 'tells' [presburger]
tells.pia:14:3: failed: 'open_key' tells no more than this function's 'tells'
  counterexample: k.raw = 4294967294, k.raw in another run = 0, what one run tells = 4294967294, what another tells = 0
tells.pia:16:30: failed: what 'parity' tells is the same whatever the secrets are, as this function has no 'tells'
  counterexample: k.raw = 1, k.raw in another run = 0, what one run tells = 1, what another tells = 0
3 proved, 2 failed, 0 skipped
```

The rules:

- **No clause means nothing.** A function without `tells` may reveal only what is the same in both runs, such as `reveal (hide 5)` or what a call before it already made public. A `tells` on a caller covers its callees: each call is held to the caller's clauses, by what the callee's own say.
- **A clause is any contract expression over the parameters**, read when the function starts. `tells k` is all of `k`, and a condition limits when: `tells (if ok then k.raw else 0)`. Several clauses add up.
- **`tells [e for i < n]` is a whole buffer**, element by element. An encryption that publishes its ciphertext says `tells [m.[i].raw ^ stream.[i].raw for i < len m]`, and a buffer it forgot to encrypt is refused.
- **Each way to call a function is covered**: a function value, a concept's requirement and a box say what they tell in their types, `(k : key) -> u32 tells k`, a generator and a task tell when they are made, and an interface shows the clause to importers.
- **`--trust-report` lists each clause**, as `trusted: that 'parity' may tell 'k.raw & 1'`. The proof says the program tells no more than that, and whether that is acceptable stays a person's decision. It is the list to read in a review.

The two runs know of a loop only its invariants, and of a call only its contract. So a value that a loop computed from secrets, and that its invariants do not describe, counts as different in each run, and the proof fails until an invariant or an `ensures` says what the value is. `tells` covers the values a program makes public. What its time tells is the check of the object's part, and neither covers [speculation](#speculation).

Worked examples: [tests/std/leak_tells.pia](https://github.com/pia-language/pia-lang/blob/main/tests/std/leak_tells.pia) for `Pia.Leak`, [tests/verify/tells.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/tells.pia) for each kind of call, and [tests/modules/tells.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/tells.pia) for interfaces.

### Erasure

A secret should not outlive its use either, since a later bug may read old memory. A function that holds a secret leaves nothing of it, on x86-64 and arm64, with no call to make and none to forget:

- **Registers and the stack.** Before it returns, it clears each register it used and its whole stack frame, spilled values included. The check of the object covers this too: a secret that a register or a stack slot still holds at a return is a compile error. So is one in a register over a call of code that does not clear what it saves, such as a C function.
- **The heap.** A buffer of secrets that becomes plain bytes, as it does when `Pia.Mem.Heap` takes it back, is overwritten first, in writes that the optimiser may not drop. This is what `explicit_bzero` and `memset_s` are for, and here the type asks for it.
- **Boxes.** A box over a concept keeps an object with a secret in a block of its own, even when it would fit in the box, and overwrites the block when the box is dropped or the object is taken out.

Code that holds no secret pays nothing. [tests/std/Inputs/leak_erase_run.pia](https://github.com/pia-language/pia-lang/blob/main/tests/std/Inputs/leak_erase_run.pia) works on a key, then searches its own stack and the freed block for it.

Some copies are outside this. A C function clears nothing of its own. Memory that a program holds on to, such as a slot of a `Pool` that was given back while the pool lives, keeps its bytes until the pool's memory goes back. A program that binds C functions on their first call can have registers saved on its stack by the loader, so link it with `-z now`. And MDS and its relatives leak what stays in the CPU's buffers, which erasure narrows and does not close.

## Speculation

Nothing in this section is built yet, and that matters most to code that handles secrets. A function on `secret t` is checked for the time that its instructions take, not for what the CPU runs after a mispredicted branch, so where an attacker shares the machine or the process, Spectre v1 can still leak a secret from it. The protection for such code is planned for a later release ([#2378](https://github.com/pia-language/pia-lang/issues/2378)). What follows is the design.

Spectre v1 is a proof problem that Pia is unusually placed to solve, because Pia knows why every index is in bounds. In C, `if (i < n) y = b[a[i] * 64]` is safe architecturally and leaks under speculation, because the branch may be mispredicted, `a[i]` read out of bounds, and the value transmitted through the address of `b`. Pia proves `i < n` before it emits the load, and the proof says where the fact came from.

A fact is **stable** when it holds on every path the CPU may speculate down. Facts from types are stable: a `u8` indexing a 256-element array is in bounds whatever the predictor does. So are facts computed from data: `i & (n - 1)` with `n` a power of two, or `min i (n - 1)`, or a select on `i < n`, because a select is not predicted. A fact that holds only because a branch went one way is **control-derived**, and a misprediction can falsify it. Loop exits are branches, so a loop index is control-derived past the end of the loop.

`Pia.Speculation` gives the semantics. A conditional branch may go either way for a window of instructions, a mispredicted path makes the same observations as a committed one, and a barrier, a select on a value or a data dependence on the resolved condition ends the window for what follows. With it:

- a load is a **transient source** when its address is in bounds only by a control-derived fact, since under speculation it can read anything;
- a **transmitter** is the address of a later load or store, a branch condition, or an operand of an instruction outside the data-independent set;
- the goal is that no transient source reaches a transmitter before the branches its fact depends on resolve.

Where the goal fails, piac protects the flow at the cheapest cut, as Blade does: it masks the index (`csel` and `CSDB` on arm64, `cmov` on x86_64) or the loaded value, with an `lfence` only where no mask fits. Each protection is a `@lower` of an ordinary Pia function whose body is the identity, so the program means the same with and without it, and the lowering is proved against the target's statement that the select is not predicted. A loop such as `sum += a[i]` needs nothing, because a transient `a[i]` only reaches an add, and its result reaches no address until the loop has ended. Speculative load hardening protects every load, and its own design document measured the cost in tens of percent. Blade showed that cutting only the flows that reach a transmitter needs far fewer protections, and Pia's stable facts shrink the set of sources before the cut is even computed.

Stability crosses function boundaries through the interface. A `requires i < n` proved by the caller with a branch is control-derived in the callee, unless the caller's proof is stable, so piac computes which `requires` are stably met at every call, as it computes purity ([ADR 0069](adr/0069-pure-and-impure-functions.md)), and publishes it.

## Indirect branches, returns and straight-line speculation

Spectre v2 needs an indirect branch for the attacker to steer. Pia has two kinds: calls through a function reference ([ADR 0071](adr/0071-function-references.md)) and calls through a box's descriptor ([ADR 0046](adr/0046-box-over-a-type-or-a-concept.md)). Where the set of targets is known to the proof, which it usually is inside a module, the call is lowered as a compare and a direct call, and there is nothing to inject; the `box_dispatch` lint already asks for this. What remains is lowered as the target's model says: a retpoline, or a plain indirect call where the model states that eIBRS holds on that CPU, with BTI or IBT landing pads on every function whose address is taken, and pointer authentication of return addresses on arm64.

Pia's types already prove that an indirect call reaches a function of the right arrow type, which is what kCFI checks at run time. The landing pads make the hardware enforce a coarser version of the same fact against an attacker who corrupts memory, so the two together are a proved policy with a hardware backstop.

Straight-line speculation and return mispredictions are a codegen property, so they are an object check: every `ret` and indirect branch is followed by the target's barrier, and each return is a thunk where the model says returns are predicted from the branch target buffer, as Retbleed showed on some cores. LLVM's flags do the work, and piac checks that the object has it.

## Facts that belong to the environment

Meltdown, L1TF, MDS, speculative store bypass and the prefetcher switches are mitigated by the kernel and microcode, and a program cannot prove them. It can state them, and they can be checked where they can be checked. The target model lists each as an environment fact, and the certificate and the trust report name every one a program relied on, so it is visible at compile time. `pia-cert check` compares those facts with a host before deployment, by reading Linux's vulnerability files or the macOS equivalents. The compiler never adds a start-up check of its own, because a static initializer that can refuse to run costs every program and gives an attacker one more way to stop it starting. A program that does want to refuse to run on a machine without a mitigation calls `Pia.Hw.require` itself, in its own code, where the call is visible and has a cost bound like any other function.

The hardware facts themselves age. eIBRS was a mitigation in 2019 and an attack surface after Branch History Injection in 2022. [ADR 0073](adr/0073-prover-identity-abi-version-and-advisories.md)'s advisories already revoke trust in a faulty prover by version range, and the same mechanism names a hardware fact and the CPUs and microcode it no longer holds on, so a certificate that used it stops verifying until the module is rebuilt with the new model.

## Rowhammer

Rowhammer is a fault, so it needs a different kind of claim. A program cannot stop another process from hammering the rows beside its pages. It can be proved correct against a machine that flips bits, and it can keep its data where flips do not land.

**Integrity under a fault model.** `Pia.Fault` is a sealed theory whose loads may return the stored word with up to `k` bits flipped, in the regions a program marks as exposed. A data structure kept with a checksum, a MAC, or two copies is then proved to return either the value that was stored or a `corrupted` error, never a wrong value. That is the shape of the fail-safe controller in [theories.md](theories.md#fail-safe-control), and it holds on any machine whose flips the model bounds, ECC or not.

**Placement.** ZebRAM, CATT and GuardION keep sensitive data out of rows next to anything an attacker controls, and they need to know how physical addresses map to DRAM rows. That mapping is the kind of hardware fact Pia measures: a battery reverse-engineers it as DRAMA did, and the result is a model of a `Pia.Dram` theory with the rows each address lands in and how far a disturbance reaches (one row for the original attack, two for Half-Double). A guard-row allocator over physically contiguous memory (Linux's 1 GiB huge pages) refines the block theory of the freeing allocators ([ADR 0100](https://github.com/pia-language/pia-lang/pull/734)) and proves that every live block has only guard rows within the disturbance distance. It is `@target(x86_64_linux)` and trusts the measured mapping, which the trust report says.

**Detection.** ANVIL watches performance counters for hammering patterns and refreshes the victim rows. That is an OS service, and Pia's part would be a proved protocol for it, which this design leaves for later.

## What this changes in the claim

Theories do not change the hardware. They change what a proof is about. With these models, a Pia proof that a function is constant time covers the instructions the CPU runs and the paths it speculates down, and a proof that a structure returns what was stored covers a machine that flips bits. What the proof trusts is the model of the machine, and each part of it is either measured by a battery on that core or checked at start-up, and named in the trust report. A vendor's list says where to look, and the battery decides.

## References

- Kocher et al., *Spectre Attacks: Exploiting Speculative Execution*, IEEE S&P 2019. Lipp et al., *Meltdown*, USENIX Security 2018.
- Carruth, *Speculative Load Hardening*, LLVM design document, 2018.
- Vassena et al., *Automatically Eliminating Speculative Leaks from Cryptographic Code with Blade*, POPL 2021.
- Cauligi et al., *Constant-Time Foundations for the New Spectre Era*, PLDI 2020.
- Shivakumar et al., *Typing High-Speed Cryptography against Spectre v1*, IEEE S&P 2023, and *Spectre Declassified*, USENIX Security 2023.
- Almeida et al., *Jasmin: High-Assurance and High-Speed Cryptography*, CCS 2017. Cauligi et al., *FaCT*, PLDI 2019. Watt et al., *CT-Wasm*, POPL 2019.
- Almeida et al., *Verifying Constant-Time Implementations* (ct-verif), USENIX Security 2016. Daniel et al., *Binsec/Rel*, IEEE S&P 2020.
- Barberis et al., *Branch History Injection*, USENIX Security 2022. Wikner and Razavi, *Retbleed*, USENIX Security 2022.
- Chen et al., *GoFetch: Breaking Constant-Time Cryptographic Implementations Using Data Memory-Dependent Prefetchers*, USENIX Security 2024 (<https://gofetch.fail>).
- LLVM `llvm.ct.select` and `__builtin_ct_select`, pull requests 166702 and 166703 (under review).
- Kim et al., *Flipping Bits in Memory Without Accessing Them*, ISCA 2014. Kwong et al., *Half-Double*, Google, 2021. Frigo et al., *TRRespass*, IEEE S&P 2020.
- Konoth et al., *ZebRAM*, OSDI 2018. Aweke et al., *ANVIL*, ASPLOS 2016. Brasser et al., *CATT*, USENIX Security 2017. van der Veen et al., *GuardION*, DIMVA 2018. Pessl et al., *DRAMA*, USENIX Security 2016.
