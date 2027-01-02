# From Pia to the machine

This chapter is about what happens after the proofs. You can write good Pia for years without knowing it. But sooner or later you'll ask what you have paid for all those contracts, or you'll want an instruction that Pia doesn't seem to use. Then it helps to have been down there once.

## Down in four steps

Here's a function that you know:

<!-- example: room.pia -->
```ocaml
let litres = int{0..1000}

(** How much fits in the tank. *)
let room (level : litres) : litres
  ensures level + result = 1000
= 1000 - level
```

`piac` doesn't go from this to the machine's instructions in one leap. It goes by way of a few smaller languages, each a bit closer to the machine than the one before. They're all written in the same way, which is called MLIR, and you can look at each of them. This is the first:

```console
$ piac --emit=mlir room.pia
module {
  func.func @room(%arg0: !pia.int<0, 1000>) -> !pia.int<0, 1000> {
    %0 = pia.constant 1000 : !pia.int<1000, 1000>
    %1 = pia.convert %0 : <1000, 1000> -> <0, 1000>
    %2 = pia.sub %1, %arg0 : <0, 1000>, <0, 1000> -> <0, 1000>
    %3 = pia.add %arg0, %2 : <0, 1000>, <0, 1000> -> <0, 1000>
    %4 = pia.constant 1000 : !pia.int<0, 1000>
    %5 = pia.cmp eq %3, %4 : <0, 1000>, <0, 1000>
    pia_contract.ensures %5
    return %2 : !pia.int<0, 1000>
  }
}
```

Each line does one thing and gives its result a name with a `%`. It looks strange, and yet everything is still there. `!pia.int<0, 1000>` is our `litres`. `%2` is the subtraction. Then `%3` to `%5` work out whether `level + result` is 1000, and `pia_contract.ensures` says that it has to be.

This is the language that Pia proves things about. When every goal is proved, it goes one step down:

```console
$ piac --emit=core room.pia
...
    %c1000_i16 = arith.constant 1000 : i16
    %0 = arith.subi %c1000_i16, %arg0 overflow<nuw> : i16
    return %0 : i16
...
```

The contract is gone, and so are the three lines that were only there for it. What was `litres` is now an `i16`, an integer of sixteen bits. And there's a new word, `overflow<nuw>`. It means that this subtraction can't go below zero, and it's there because Pia has proved it.

The next step is LLVM, which many compilers share, for Rust, Swift and C among others. And after that come the instructions, and for `room` those are two: load 1000, and subtract.

## What the contracts cost

Nothing, then, when the program runs. And now and then they pay you back.

Take two days of levels, one for each hour, and keep the higher of the two:

<!-- example: peaks.pia -->
```ocaml
module Tank.Peaks : Peaks

interface Peaks = sig
  let litres = int{0..1000}

  (** The higher of two days' levels, for each hour. *)
  let peaks : (a : [litres; 24]) -> (b : [litres; 24]) -> (c : inout mutable [litres; 24]) -> unit
    ensures forall (h in 0..24). c.[h] = (if a.[h] > b.[h] then a.[h] else b.[h])
end

let peaks (a : [litres; 24]) (b : [litres; 24]) (c : inout mutable [litres; 24]) : unit
= for h in 0..24
    invariant forall (p in 0..h). c.[p] = (if a.[p] > b.[p] then a.[p] else b.[p])
  do
    c.[h] <- if a.[h] > b.[h] then a.[h] else b.[h]
  done
```

Have a look at the instructions. We name the machine that they are for, so that you get the same as I did, whatever computer you're sitting at:

```console
$ piac --emit=asm --target=arm64-apple-macosx14.0.0 --cpu=apple-m1 peaks.pia
...
	ldp	q0, q1, [x0]
	ldp	q2, q3, [x2]
	umax.8h	v0, v0, v2
	umax.8h	v1, v1, v3
	stp	q0, q1, [x4]
	ldr	q0, [x0, #32]
	ldr	q1, [x2, #32]
	umax.8h	v0, v0, v1
	str	q0, [x4, #32]
	ret
...
```

There's no loop any more, and no `if`. `umax.8h` takes eight levels from each day at once and gives the higher of each pair. Three of those make 24.

To get there, the compiler had to be sure of a few things. No index is out of bounds, so there's nothing to check in between. And `c` isn't the same memory as `a` or `b`, so that writing one hour can't change another that hasn't been read yet. In most languages a compiler has to guess at these, or test them while the program runs, or give up. Here they have been proved, or they follow from [who owns what](owners.md).

So before you do anything clever, write it the plain way and look at what comes out. It's often this.

## Your own way down

Sometimes it isn't. There's an instruction that would do the job, or a better order of the loops, and the compiler doesn't find it. For that you can say yourself what a function turns into:

<!-- example: lowered.pia -->
```ocaml
(** The higher of two days' levels, for each hour. *)
let peaks (a : [u16; 24]) (b : [u16; 24]) (c : inout mutable [u16; 24]) : unit
  @lower("linalg.map { arith.maxui } ins($a, $b : $a.type, $b.type) outs($c : $c.type)")
  ensures forall (h in 0..24). c.[h] = (if a.[h] > b.[h] then a.[h] else b.[h])
= for h in 0..24
    invariant forall (p in 0..h). c.[p] = (if a.[p] > b.[p] then a.[p] else b.[p])
  do
    c.[h] <- if a.[h] > b.[h] then a.[h] else b.[h]
  done
```

`@lower` holds a piece of MLIR that takes the place of the body, one step above LLVM. `linalg.map` does something for each element of its inputs, and what it does here is `arith.maxui`, the larger of two unsigned integers. `$a`, `$b` and `$c` are our parameters, and `$a.type` is the type that one has down there.

The levels are `u16` now. Pia can follow MLIR with whole machine integers, but not yet with ranges like `litres`.

The body is still there. It says what the function means, in Pia, and it's proved as before. And then there's one more goal:

```console
$ piac --verify lowered.pia
...
lowered.pia:3:3: proved: the lowering of 'peaks' meets its contract: the postcondition holds [smt]
9 proved, 0 failed, 0 skipped
```

Pia knows what `linalg.map` and `arith.maxui` do. So it can prove that your MLIR does what the function promises. Let me get it wrong, and only copy the first of the two days:

<!-- example: copied.pia -->
<!-- expect: fail -->
```ocaml
(** The higher of two days' levels, for each hour. *)
let peaks (a : [u16; 24]) (b : [u16; 24]) (c : inout mutable [u16; 24]) : unit
  @lower("linalg.copy ins($a : $a.type) outs($c : $c.type)")
  ensures forall (h in 0..24). c.[h] = (if a.[h] > b.[h] then a.[h] else b.[h])
= for h in 0..24
    invariant forall (p in 0..h). c.[p] = (if a.[p] > b.[p] then a.[p] else b.[p])
  do
    c.[h] <- if a.[h] > b.[h] then a.[h] else b.[h]
  done
```

```console
$ piac --verify copied.pia
...
copied.pia:3:3: failed: the lowering of 'peaks' meets its contract: the postcondition holds
  counterexample: h = 0
8 proved, 1 failed, 0 skipped
```

In most languages, this is where you leave the safe part. You write a few lines for the machine and hope. Here you can write them and still have the same promise.

That's also how Pia can be extended. New machines bring new instructions all the time, and nobody has to wait until the compiler learns about them. You write a function with a contract, a plain body, and a way down. The vectors in [`Pia.Simd`](../library.md) are made like that, in the library and not in the compiler.

## When Pia can't follow

Pia doesn't know what everything in MLIR means. It knows nothing yet about floats down there, for one. Then it says so, and the goal fails. If you still want it, you have to mark the file `@trusted`, and the lowering appears in the trust report beside [the C that you call](foreign.md).

Then it's you who says that the two are the same, and you should have a reason. A good one is a test. With `--lower=off`, `piac` ignores every `@lower` and compiles the bodies, so you can build your program both ways, run both, and compare.

## Which one to use

- Write the plain loop first. Look at it with `--emit=asm` if it matters.
- If a loop comes out badly, try to write it so that each step does the same. `c.[h] <- if …` is easier for the compiler than an `if` that only sometimes writes.
- If that doesn't help, see whether the library has it.
- Then write a `@lower`, in a small function with a contract, and stay with what Pia can prove.
- Use a trusted one when it's worth it, and test it against the body.

## Try it

1. Look at `room.pia` with `--emit=core` after you have removed the `ensures`. Is `overflow<nuw>` still there? Where does it come from?
2. Write `lows`, which keeps the lower of the two days. The instruction is `arith.minui`.
3. Write `peaks` in `peaks.pia` so that it takes two arrays and changes the second, and only writes an hour when the level is higher. Is it still three steps? Look for the `umax`.
4. In `lowered.pia`, change `h in 0..24` in the `ensures` to `h in 0..12`. Does everything prove? Should it?
