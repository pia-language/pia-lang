# When the prover was wrong

Pia refuses to compile a program until it is proved, so the worst bug `piac` can have is a proof of something false. It has had dozens. Each was filed as a public issue with a program that showed it, and the ones still open are in [the list of open P0 bugs](https://github.com/pia-language/pia-lang/issues?q=is%3Aissue+is%3Aopen+label%3Abug+label%3AP0).

This page takes three of them. For each it gives the false program, what `piac` said at the time, how the bug was found, and what `piac` says now. The first output in each section is copied from the issue or its fix. The rest is checked by the test suite.

## Two names for one buffer

This function was proved to return 0. Compiled and run with `c` true, it returned 1.

<!-- example: pick.pia -->
<!-- expect: fail -->
```ocaml
let pick (c : bool) (a : inout mutable [u8]) (b : [u8]) : u8
  requires len a = 1 && len b = 1 && a.[0] = 0 && b.[0] = 0
  ensures result = 0
= let k = if c then a else b in
  a.[0] <- 1;
  k.[0]
```

```text
min.pia:3:3: proved: the postcondition holds [smt]
```

When `c` is true, `k` is another name for `a`, so writing 1 to `a` changes `k` as well. The verifier gave the result of the `if` a buffer of its own, with a copy of the contents, and the write to `a` never reached it ([#1797](https://github.com/pia-language/pia-lang/issues/1797)). It was found while another bug was being fixed.

A write now reaches every name for the same memory, and `piac` finds the case that goes wrong:

```console
$ piac --verify pick.pia
pick.pia:5:3: proved: the index is within bounds [presburger]
pick.pia:6:3: proved: the index is within bounds [presburger]
pick.pia:3:3: failed: the postcondition holds
  counterexample: c = true, len a = 1, len b = 1
2 proved, 1 failed, 0 skipped
```

With the postcondition the program does have, it proves:

<!-- example: pick_fixed.pia -->
```ocaml
let pick (c : bool) (a : inout mutable [u8]) (b : [u8]) : u8
  requires len a = 1 && len b = 1 && a.[0] = 0 && b.[0] = 0
  ensures result = (if c then 1 else 0)
= let k = if c then a else b in
  a.[0] <- 1;
  k.[0]
```

## Two failures that proved each other

`assert false` should never be proved in code that can run. Here it was:

<!-- example: chosen.pia -->
<!-- expect: fail -->
```ocaml
let pair = type { a : [u32]; b : [u32] }
let touch (p : inout mutable pair) : unit = ()
let probe (p : borrowed(q) inout mutable pair) (q : inout mutable pair) (c : bool) : unit
= (if c then p <- q else ());
  touch p;
  assert false
```

```text
3 proved, 0 failed
```

The `touch p` writes through two buffers that the `if` chose between, which `piac` does not support, so it raises a goal that cannot hold for each of them. A goal may assume the ones before it. By mistake, the first of these two could also assume the second, which is false, and from a false assumption anything follows. The second was then proved from the first, and so was everything after ([#1352](https://github.com/pia-language/pia-lang/issues/1352)).

A number gave it away. A search for the bound on how many calls `Pia.Mem.Nodes.grow` makes settled on 176, and counting by hand gave about 240. Part of the function was being proved from a contradiction, so its calls did not count.

The bug had hidden a real one. Once it was fixed, `Pia.Mem.BtreePools` stopped proving, because on the path where memory runs out it moved a counter before the stores had grown.

Now the first goal fails, and the build stops there:

```console
$ piac --verify chosen.pia
chosen.pia:5:3: failed: the write reaches a known buffer (writing through a slice chosen by an 'if' or 'match' is not supported yet; write before choosing)
  counterexample: len p.a = 0, len p.b = 0, len q.a = 0, len q.b = 0, c = false
chosen.pia:5:3: proved: the write reaches a known buffer (writing through a slice chosen by an 'if' or 'match' is not supported yet; write before choosing) [smt]
chosen.pia:6:3: proved: the assertion holds [smt]
2 proved, 1 failed, 0 skipped
```

The later lines still say `proved`, since each goal may assume the ones before it, and one of those is the goal that failed. A program with any failed goal does not compile.

## A NaN that proved anything

A generic function is proved once, for every type. `same` returns what it is given, so its contract looks safe:

<!-- example: nan.pia -->
<!-- expect: fail -->
```ocaml
let same (v : type) (a : v) : v
  ensures result = a
= a

let wrong (z : f32) : i32
  requires (z = z) = false
  ensures result = 1
= let r = same z in
  0
```

```text
nan.pia:7:3: proved: the postcondition holds [smt]
```

`wrong` returns 0 and was proved to return 1. The proof of `same` reads `=` as "is the same value". A caller at `f32` read it as floating-point equality, where a NaN is not equal to itself. So for a NaN the caller was told `z = z`, which its own precondition says is false ([#2191](https://github.com/pia-language/pia-lang/issues/2191)). It was found while fixing something else, and closed two hours after it was filed.

An instance now keeps the meaning its proof used:

```console
$ piac --verify nan.pia
nan.pia:2:3: proved: the postcondition holds [generic]
nan.pia:7:3: failed: the postcondition holds
  counterexample: z = nan
nan.pia:1:1: proved: 'same<f32>' is an instance of the generic proof of 'same' [generic]
2 proved, 1 failed, 0 skipped
```

What `same` does promise about a float is that its bits are unchanged, and that proves:

<!-- example: nan_fixed.pia -->
```ocaml
let same (v : type) (a : v) : v
  ensures result = a
= a

let kept (z : f32) : f32
  ensures to_bits result = to_bits z
= same z
```

## What stops the next one

Fixing a bug adds its program to the tests, so that one does not come back. Three things look for bugs nobody has met yet:

- **`pia-check`**, a separate program written in Pia and itself proved. It reads what `piac` did with a module, and checks that every goal the contract rules ask for was raised and proved. It also checks that no goal assumes something that comes later, which is the mistake in the second story ([the contract checker](verifier.md#the-contract-checker)).
- **Rules proved in Lean.** The rule for calls, and the rules for which goals a function needs, are proved sound in Lean 4, apart from the C++ that applies them ([what a build trusts](threat-model.md#what-a-proved-build-trusts)).
- **Comparing translations.** A contract is translated for Z3, for Lean and into code. CI works out the library's spec functions all three ways and fails when the answers differ ([how](verifier.md#comparing-the-translations)).

None of this makes the next false proof impossible. `piac` is still a large C++ program, built on Z3, MLIR and LLVM, and a proof trusts all of it. [What a proved build guarantees](threat-model.md) lists every part.
