# coal, a build tool that proves its own gate

[coal](../coal.md) builds Pia packages. It is written in Pia, so every function in it is proved before it compiles, and it builds itself with the same rules it holds other packages to. This page is about what that proof covers, and where it stops.

## The mistake it is there to prevent

`piac` can compile a module first and solve its goals afterwards, which lets a build work on many modules at once. The object it writes is marked *pending* until the proofs are in. While coal was being designed, a test showed that `piac --link` ignored the mark ([#1690](https://github.com/pia-language/pia-lang/issues/1690)). This function promises something false for every odd number, and it was linked into a program that ran:

<!-- example: bad.pia -->
<!-- expect: fail -->
```ocaml
let half (x : u32) : u32
  ensures result * 2 = x
= x / 2
```

`piac` refused it when asked to prove it. The build just never asked. `piac --link` now refuses a pending module itself, but the lesson is about build tools: a proof protects nothing if the step that checks for it can be skipped.

## The gate

coal links a module only when its gate opens. The gate is given a manifest, which lists the module's goals, and a file for each goal that should hold a signed proof. This is the contract, from [`Gate.pia`](https://github.com/pia-language/pia-lang/blob/main/tools/coal/src/Coal/Gate.pia):

<!-- untested: part of an interface, which coal's own build proves -->
```ocaml
let gate : (k : signer) -> (kind : [u8]) -> (m : [u8]) -> (files : [[u8]]) -> bool
  requires Coal.Evidence.small m && Coal.Evidence.is_manifest m && len kind <= 64
  requires len files = Coal.Evidence.goals m
  ensures result <==> (forall (i in 0 .. Coal.Evidence.goals m).
    len files.[i] <= 4000000000 && backed k kind files.[i] m (Coal.Evidence.goal_at m i))
```

`backed` says that the file was signed by the key `k`, that it says "proved", and that it is about this very goal and this very solver. The `<==>` works in both directions: the gate never opens with a proof missing, and never stays shut when they are all there.

Here is the same gate in miniature, with a mistake that is easy to make. It checks that each proof is signed, and forgets to check which goal it is a proof of:

<!-- example: gate.pia -->
<!-- expect: fail -->
```ocaml
let proof = type { goal : u32; signed : bool }

let gate (goals : [u32]) (proofs : [proof]) : bool
  requires len proofs = len goals
  ensures result <==> (forall (i in 0 .. len goals).
    proofs.[i].signed && proofs.[i].goal = goals.[i])
= let i : mutable usize = 0 in
  while i < len goals && proofs.[i].signed
    invariant i <= len goals
    invariant forall (j in 0 .. i). proofs.[j].signed && proofs.[j].goal = goals.[j]
    decreases len goals - i
  do i <- i + 1 done;
  i = len goals
```

```console
$ piac --verify gate.pia
gate.pia:9:5: proved: the loop invariant holds on entry [presburger]
gate.pia:10:5: proved: the loop invariant holds on entry [smt]
gate.pia:8:26: proved: the index is within bounds [presburger]
gate.pia:12:13: proved: '+' does not overflow usize [presburger]
gate.pia:9:5: proved: the loop invariant holds after each iteration [presburger]
gate.pia:10:5: failed: the loop invariant holds after each iteration
  counterexample: j = 0, len goals = 1, len proofs.goal = 1
gate.pia:11:5: proved: the measure decreases [presburger]
gate.pia:5:3: proved: the postcondition holds [smt]
7 proved, 1 failed, 0 skipped
```

One goal and one signed proof are enough to show it: the proof can be of something else. With the comparison in the loop, it proves:

<!-- example: gate_fixed.pia -->
```ocaml
let proof = type { goal : u32; signed : bool }

let gate (goals : [u32]) (proofs : [proof]) : bool
  requires len proofs = len goals
  ensures result <==> (forall (i in 0 .. len goals).
    proofs.[i].signed && proofs.[i].goal = goals.[i])
= let i : mutable usize = 0 in
  while i < len goals && proofs.[i].signed && proofs.[i].goal = goals.[i]
    invariant i <= len goals
    invariant forall (j in 0 .. i). proofs.[j].signed && proofs.[j].goal = goals.[j]
    decreases len goals - i
  do i <- i + 1 done;
  i = len goals
```

## Nothing links without asking

A correct gate can still be walked around. So the function that adds a module coal has built to the link takes a value of the type `passed`, which is [`@sealed`](../tour.md): only `Coal.Gate` can make one, and it makes one only when the gate opened, or when the module came already proved with the toolchain. Code that tries to make its own is refused. This is `piac` on a small module `Gate` of the same shape, and another that tries:

```text
Link.pia:3:38: error: Gate.passed is sealed: only Gate can make one or replace its fields, so it cannot be built here; use the functions Gate exports
```

## What else is proved

- **Build order.** Every module is built after all the modules it imports. If imports go round in a circle there is no such order, and coal shows the circle ([`Order.pia`](https://github.com/pia-language/pia-lang/blob/main/tools/coal/src/Coal/Order.pia)).
- **Reading files.** Manifests, proofs, `coal.toml` and `coal.lock` are read without going out of bounds, whatever bytes are in them.
- **Hashes and signatures.** coal checks these with [`Pia.Crypto`](../library.md), which is proved against the published standards, and not with a C library.

## coal builds coal

coal is 27 modules and 6,445 lines, contracts and comments included. This is how long it takes to build itself, before and after signature checks in Pia were [made as fast as the C's](signatures.md):

| Build | Before (`f92a210`) | After (`a8701ef`) |
| --- | --- | --- |
| Clean, with the library that came with the toolchain already proved | 78 s | 70 s |
| Again, with nothing changed | 9.5 s | 6.1 s |

The clean build solves 4,173 goals at `a8701ef`, and the second solves none. Both columns were measured one after the other on a cloud machine with 4 x86_64 cores: the clean builds once each, the others as the middle of three runs.

Six seconds is still long for a build with nothing to do. coal checks the signature on every stored proof again, so that a changed one is caught. But it also has `piac` write every module's interface again, and that is now most of the time ([#2303](https://github.com/pia-language/pia-lang/issues/2303)).

A test in CI has coal build coal, has the result do it again, and compares the two programs byte for byte. It then adds a false function to one module, and both must refuse it.

## Where the proof stops

coal's own source has no `extern`, no `unsafe` and no `assume`. It still trusts what it stands on:

- **The programs it runs**: `piac` and the solver, which decide whether a goal holds, and `pia-cert`, `git` and the C compiler.
- **The operating system**, through the contracts that `Pia.Sys` states for its calls.
- **Whoever can read the signing key.** The key coal makes for your machine catches a proof that was damaged, or copied from somewhere else. It does not stop someone who can already read your files.
- **The code around the gate.** The contract speaks about the bytes the gate was handed. That those bytes belong to the object being linked is ordinary code in coal, which the gate's contract does not cover.

[What a proved build guarantees](../threat-model.md) has the full list for any Pia program.
