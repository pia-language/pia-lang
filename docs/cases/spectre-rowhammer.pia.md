# Spectre, Meltdown and Rowhammer

In January 2018, two papers showed that a CPU can be made to read memory
its program never reads. Spectre trains the branch predictor so that a
bounds check is speculatively skipped. Meltdown lets a user program read
kernel memory in the window before the CPU notices the fault. Neither
leaves a trace in the program's results, because the work is thrown
away, but both leave one in the cache, and timing the cache reads it
back. Four years earlier, Kim and colleagues at Carnegie Mellon and Intel
had shown that reading one row of DRAM fast enough flips bits in the rows
beside it. In 2015, Google's Project Zero turned those flips into a
privilege escalation on Linux. They called the attack Rowhammer.

These attacks aren't like the other bugs in this series. The source
contains no mistake. The programs did what they said, and the hardware
did more. Every mitigation compilers ship against them depends on a stated
fact about the hardware: a select is not predicted on its value, an
instruction on Arm's DIT list takes the same time for every operand, a
fault flips bits in at most so many rows. Pia already proves programs
against hardware that misbehaves in stated ways, as the GPU float model
and the litmus battery show, and these facts are of the same kind.
Written as theories, they let a program be checked against the attack at
compile time.

This page is a literate Pia file,
[`docs/cases/spectre-rowhammer.pia.md`](https://github.com/pia-language/pia-lang/blob/main/docs/cases/spectre-rowhammer.pia.md).
The `pia` blocks are the fixed program, which the test suite proves, and
the other code blocks are the broken versions, each checked to fail
exactly as shown. Everything on this page proves with today's piac. The
theories are written by hand here. Having the compiler write them, and
check the machine code against them, is the design in
[ADR 0104](../adr/0104-hardware-attacks-are-theories.md) and
[Hardware attacks as theories](../hardware-attacks.md), and is not built
yet. The table at the end says which part is which.

## Spectre: a bounds check the CPU skips

The Spectre paper's first example is a bounds check that guards a read,
and a second read indexed by the first one's value:

```c
if (x < array1_size)
    y = array2[array1[x] * 512];
```

The check is correct, and in C or in Pia it proves the read of `array1`
in bounds. But the CPU guesses which way the branch goes before it has
`array1_size`, and an attacker who has trained it to guess "taken" can
call this with an `x` far out of bounds. Then `array1[x]` reads any byte
in the process, and the read of `array2` puts a line in the cache that
depends on that byte. Nothing is committed, and the byte is gone from the
program's state, but timing the reads of `array2` gives it back.

To check that, the proof has to know that the branch may go the wrong
way. Here that is a theory with one function, `taken`, which says which
way the CPU went on a condition, and no axioms, because the predictor can
go either way:

<!-- example: guard.pia -->
<!-- expect: fail -->
```ocaml
let theory Speculation = sig
  let spec taken : (c : bool) -> bool
end

let model predictor : Speculation = struct
  let spec taken (c : bool) : bool = c
end

\ On the path the CPU took into the branch, is the read in bounds?
let lemma guarded (x : u32) (size : u32) : unit
  requires size <= 256
  requires Speculation.taken (x < size)
  ensures x < size
= ()
```

`piac` refuses it, and the counterexample is the attack:

```console
$ piac --verify guard.pia
guard.pia:13:3: failed: the postcondition holds
  counterexample: x = 65540, size = 27
0 proved, 1 failed, 0 skipped
```

The CPU entered the branch with `x` at 65540 and `array1` 27 long. The
model, in which the CPU always guesses right, is there to show the theory
is consistent, and it is sealed: a proof sees only what the theory
states, and the theory states nothing about the predictor. This is the
same move as the memory-order theory in
[theories.md](../theories.md#happens-before-and-memory-orders), where the
sequentially consistent model would prove what real hardware does not.

The fix the Linux kernel uses, `array_index_nospec`, masks the index with
arithmetic instead of trusting the branch. A mask is data, not a guess,
so the fact it gives holds on every path the CPU can take. In Pia the
masked read proves without the branch at all, and so does the lemma that
says it stays in bounds whichever way the CPU went:

```pia
let theory Speculation = sig
  let spec taken : (c : bool) -> bool
end

let model predictor : Speculation = struct
  let spec taken (c : bool) : bool = c
end

let lemma masked (x : u32) : unit
  requires Speculation.taken (x < 256)
  ensures (x & 255) < 256
= ()

let read_masked (array1 : [u8; 256]) (x : u32) : u8
= array1.[x & 255]
```

ADR 0104 makes this automatic for code that asks for it. The verifier already knows why every index
is in bounds, so it can tell a fact from a type or a mask, which holds on
every speculated path, from a fact that holds only because a branch went
one way. It then masks just the loads that depend on the second kind and
whose values reach another address. A loop such as `sum += a[i]` needs no
mask, because a speculative `a[i]` only reaches an add. Speculative load
hardening protects every load, which is why it is expensive.

## Timing: a secret in a branch

Spectre reads a secret through the cache. A plainer leak is a branch on
the secret itself, since how long the code takes then depends on it. A
secret in Pia can be a distinct type ([ADR 0064](../adr/0064-distinct-types.md)),
and a distinct type has no operators until it derives them, so the
comparison that would feed a branch is refused:

<!-- example: branch.pia -->
<!-- expect: fail -->
```ocaml
let secret = type u8

let matches (s : secret) (guess : u8) : u32
= if s = guess then 1 else 0
```

```console
$ piac --verify branch.pia
branch.pia:4:8: error: '=' compares two values of one record type, found secret and u8
  = if s = guess then 1 else 0
         ^
```

The branchless version computes the same answer with an exclusive or, an
add and a shift. Its contract says exactly what it computes, so callers
reason about it as if it were the `if`:

```pia
let secret = type u8

\ d is zero exactly when they match; d + 255 then reaches bit 8 only when d is not zero.
let matches (s : secret) (guess : u8) : u32
  ensures result = (if u8 s = guess then 1 else 0)
= let d : u32 = u8 s ^ guess in
  1 - ((d + 255) >> 8)
```

The `u8 s` that unwraps this secret is allowed anywhere, so a distinct
type alone doesn't stop a program from branching on the unwrapped value.
The library's `secret t`, in [`Pia.Leak`](../library.md), does: only that
module's code reads one, the way out is `reveal`, and the trust report
lists each call of it ([the tour](../tour.md#records) has an example).

LLVM can turn a branchless expression back into a branch, so piac also
follows each secret through the final machine code, and fails the build if
one reaches a branch, an address, a division or an instruction that a timing
battery has not measured to take the same time whatever it works on
([hardware attacks](../hardware-attacks.md#secrets-and-constant-time)). On
arm64 such code runs with Arm's DIT flag set, where the CPU has it. On the M3
that flag also turns off the data memory-dependent prefetcher that the GoFetch
attack used.

The rest of ADR 0104 is designed.

## Meltdown: a fact about the operating system

Meltdown has no program-level fix. It is mitigated by the kernel, which
unmaps itself from user page tables (KPTI), and by microcode. A Pia
program can't prove that, but it can state it and check it. In ADR 0104
the mitigation is an environment fact in the target model. A program that
relies on it has that fact listed in its certificate and trust report, so
it can be inspected at compile time, and `pia-cert check` compares it with
a host's `/sys/devices/system/cpu/vulnerabilities/` files before deployment.
The compiler never adds a start-up check that can refuse to run. A program
that wants one calls `Pia.Hw.require` in its own code. Its cousins,
L1TF and MDS, leak what is left in the CPU's buffers, and the part of
their mitigation that belongs to the program is erasing secrets. That part
is built: a function that holds a `secret t` clears its registers and its
stack before it returns, secrets in the heap are overwritten when their
memory is given back, and piac refuses machine code that leaves one behind
([erasure](../hardware-attacks.md#erasure)). The rest of this section is
not built yet, and no code here claims it is.

## Rowhammer: proved correct on a machine that flips bits

Rowhammer can't be stopped by the program being attacked, because the
attacker hammers rows the program doesn't control. What a program can do
is be correct on a machine that flips bits, and that is a claim a theory
can state. `Hammer` says which rows the attack disturbed and which bits it
flipped there. Its axioms are the fault model: a disturbed row has at
least one bit flipped, and in one refresh window at most one row a
program uses is disturbed. That is true when its rows are far enough
apart, which is what guard rows and placement provide. A read through a
single copy can't be trusted:

<!-- example: one_copy.pia -->
<!-- expect: fail -->
```ocaml
let theory Hammer = sig
  let spec flipped : (row : u32) -> bool
  let spec noise : (row : u32) -> u64
  let axiom flips_some (r : u32) requires flipped r ensures noise r <> 0
  let axiom one_victim (r1 : u32) (r2 : u32) @trigger(flipped r1, flipped r2)
    requires flipped r1 && flipped r2
    ensures r1 = r2
end

let model bad_row : Hammer = struct
  let spec flipped (r : u32) : bool = r = 7
  let spec noise (r : u32) : u64 = 1
end

let spec read (r : u32) (v : u64) : u64 = if Hammer.flipped r then v ^ Hammer.noise r else v

let lemma one_copy (v : u64) (r : u32) : unit
  ensures read r v = v
= ()
```

```console
$ piac --verify one_copy.pia
...
one_copy.pia:18:3: failed: the postcondition holds
  counterexample in the model 'bad_row': v = 1, r = 7
...
```

Two copies in different rows, compared on every read, are enough. If they
agree, at most one of them was disturbed, and a disturbed copy differs
from the value, so neither was. The proof needs no case analysis by hand:

```pia
let theory Hammer = sig
  let spec flipped : (row : u32) -> bool
  let spec noise : (row : u32) -> u64
  let axiom flips_some (r : u32) requires flipped r ensures noise r <> 0
  let axiom one_victim (r1 : u32) (r2 : u32) @trigger(flipped r1, flipped r2)
    requires flipped r1 && flipped r2
    ensures r1 = r2
end

let model bad_row : Hammer = struct
  let spec flipped (r : u32) : bool = r = 7
  let spec noise (r : u32) : u64 = 1
end

let spec read (r : u32) (v : u64) : u64 = if Hammer.flipped r then v ^ Hammer.noise r else v

\ Two copies in different rows that agree on a read hold the value that was stored.
let lemma two_copies (v : u64) (r1 : u32) (r2 : u32) : unit
  requires r1 <> r2
  requires read r1 v = read r2 v
  ensures read r1 v = v
= ()
```

When they disagree, the program reports corruption instead of returning
a wrong value. The model `bad_row`, where only row 7 is ever disturbed, proves the fault
model consistent, which is the check that keeps a theory's axioms from
proving anything at all. It has to have a disturbed row: a model where
none ever is would meet both axioms without either applying, and piac
rejects that.
The fault model is as good as its bound. `one_victim` is the claim that
copies placed far enough apart can't both be hit, and ADR 0104 plans to
make that a proof too: a guard-row allocator over a DRAM row map measured
on the machine, on Linux, where huge pages give a program physically
contiguous memory.

Every goal on this page is proved:

```console
$ piac --verify spectre-rowhammer.pia.md
...
16 proved, 0 failed, 0 skipped
```

## What is built and what is designed

| Part | Today | ADR 0104 |
| --- | --- | --- |
| Spectre v1 | A hand-written `Speculation` theory checks a gadget; masked reads prove. Code that handles secrets has no protection yet | The verifier tells stable facts from control-derived ones and masks only loads that need it, where a program asks with `@harden(spectre)` and in code that handles secrets |
| Spectre v2 and straight-line speculation | Nothing | Indirect calls devirtualised by proof; retpolines, BTI or IBT and barriers by target, checked in the object |
| Timing leaks | `Pia.Leak`'s `secret t`, which code cannot branch on, with `select` and `reveal`, branchless code with exact contracts, the object checked after optimisation against the instructions measured data-independent, DIT on arm64, and registers, stack and freed memory cleared of secrets. What a function reveals is proved, over two runs, to be no more than its `tells` says | Nothing more is planned |
| Meltdown, L1TF, MDS | Secrets erased when a function returns or their memory is freed | Environment facts listed in the certificate and checked against a host before deployment, an opt-in run-time check |
| Rowhammer | A hand-written fault model; duplicated data proved correct under it | `Pia.Fault` in the library, and a guard-row allocator over a measured DRAM map on Linux |

Every hardware fact in ADR 0104 is measured on the core it describes, by
a battery like the GPU float battery, or checked against the host. A vendor's
list says which instructions to test, and the battery decides. When an
attack breaks a mitigation, as Branch History Injection broke eIBRS in
2022, an advisory revokes that fact and every proof that used it.

## Sources

- Kocher et al., [*Spectre Attacks: Exploiting Speculative Execution*][spectre], IEEE S&P 2019 (preprint January 2018).
- Lipp et al., [*Meltdown: Reading Kernel Memory from User Space*][meltdown], USENIX Security 2018.
- Kim et al., [*Flipping Bits in Memory Without Accessing Them*][kim], ISCA 2014.
- Seaborn and Dullien, [*Exploiting the DRAM rowhammer bug to gain kernel privileges*][p0], Project Zero, March 2015.
- The Linux kernel's [speculation document][linux], which describes `array_index_nospec`.
- Chen et al., [*GoFetch*][gofetch], USENIX Security 2024.

[spectre]: https://spectreattack.com/spectre.pdf
[meltdown]: https://meltdownattack.com/meltdown.pdf
[kim]: https://users.ece.cmu.edu/~yoonguk/papers/kim-isca14.pdf
[p0]: https://googleprojectzero.blogspot.com/2015/03/exploiting-dram-rowhammer-bug-to-gain.html
[linux]: https://www.kernel.org/doc/html/latest/staging/speculation.html
[gofetch]: https://gofetch.fail
