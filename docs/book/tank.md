# A tank that never overflows

A tank holds 1000 litres. Water flows in, and we want to know the new level. Save this as `tank.pia`:

<!-- example: tank.pia -->
<!-- expect: fail -->
```ocaml
let fill (level : u16) (inflow : u16) : u16 = level + inflow
```

`let` defines `fill`. It takes two numbers, `level` and `inflow`, each written with its type, and the type after the last colon is the type of the result. A `u16` is a whole number from 0 to 65535, which is plenty of room for a tank of 1000 litres.

Most compilers accept this and move on. Ask Pia to prove it:

```console
$ piac --verify tank.pia
tank.pia:1:53: failed: '+' does not overflow u16
  counterexample: level = 65535, inflow = 65535, result = 131070
0 proved, 1 failed, 0 skipped
```

Pia looked for a level and an inflow that break the addition, and it found a pair. Their sum is 131070, and a `u16` can't hold that. The two numbers are called a *counterexample*, and the claim they break, that this `+` does not overflow, is called a *goal*. Pia raises a goal wherever a program could go wrong, and a program with a failed goal doesn't compile.

## Saying what you know

You might object that no tank holds 65535 litres. You know that, but the function doesn't say so, and Pia only believes what the program says. So say it:

<!-- example: tank_promise.pia -->
<!-- expect: fail -->
```ocaml
let capacity : u16 = 1000

let fill (level : u16) (inflow : u16) : u16
  requires level <= capacity
  ensures result <= capacity
= level + inflow
```

`requires` is what a caller must make true before it calls `fill`. `ensures` is what `fill` promises in return, and `result` is the value it gives back. The two together are the function's *contract*. Now there are two goals, and both fail:

```console
$ piac --verify tank_promise.pia
tank_promise.pia:6:9: failed: '+' does not overflow u16
  counterexample: level = 1000, inflow = {{[0-9]+}}, result = {{[0-9]+}}
tank_promise.pia:5:3: failed: the postcondition holds
  counterexample: level = 596, inflow = 1431
0 proved, 2 failed, 0 skipped
```

Read the second one slowly, because it is a real flood. The tank was a little over half full, 1431 litres arrived, and nothing in the code shut the valve. A test might have tried a full tank or an empty one. It is hard to imagine anyone writing a test with 596 and 1431 in it, and Pia needed no imagination to find them.

The program has never said what happens when the water doesn't fit, so decide that now. Here the valve closes when the tank is full:

<!-- example: tank_full.pia -->
```ocaml
let capacity : u16 = 1000

let fill (level : u16) (inflow : u16) : u16
  requires level <= capacity
  ensures result <= capacity
= if inflow <= capacity - level then level + inflow else capacity
```

```console
$ piac --verify tank_full.pia
tank_full.pia:6:25: proved: '-' does not overflow u16 [presburger]
tank_full.pia:6:44: proved: '+' does not overflow u16 [presburger]
tank_full.pia:5:3: proved: the postcondition holds [presburger]
3 proved, 0 failed, 0 skipped
```

The word in brackets says which part of Pia found the proof, and you can ignore it until proofs get slow. What matters is how much was proved. There are about 65 million pairs of a level and an inflow that `fill` accepts, and the promise holds for all of them.

The first line of the report is worth a second look. `capacity - level` would go below zero if the level were over 1000, and a `u16` can't be negative. It never happens, because `requires level <= capacity` rules it out. The condition you wrote for one goal has paid for another.

## A promise that says too little

Here is another `fill`, with the same contract:

<!-- example: tank_empty.pia -->
```ocaml
let capacity : u16 = 1000

let fill (level : u16) (inflow : u16) : u16
  requires level <= capacity
  ensures result <= capacity
= 0
```

```console
$ piac --verify tank_empty.pia
tank_empty.pia:5:3: proved: the postcondition holds [{{[a-z]+}}]
1 proved, 0 failed, 0 skipped
```

This tank never overflows, because every time water arrives the program says that the tank is empty. Pia proved exactly what we asked for, and we asked for too little. A proof is only as good as the promise it proves, so when a contract passes, it is worth asking what silly function would pass it too.

What we want is that no water is lost while there is room for it, and that filling never lowers the level:

<!-- example: tank_kept.pia -->
<!-- expect: fail -->
```ocaml
let capacity : u16 = 1000

let fill (level : u16) (inflow : u16) : u16
  requires level <= capacity
  ensures result <= capacity
  ensures result >= level
  ensures level + inflow <= capacity ==> result = level + inflow
= 0
```

Read `==>` as "implies": if the water fits, then the result is the sum. The sum in that line can't overflow, because arithmetic in a contract is ordinary mathematics, where numbers have no largest value. The empty tank is caught:

```console
$ piac --verify tank_kept.pia
...
tank_kept.pia:6:3: failed: the postcondition holds
...
1 proved, 2 failed, 0 skipped
```

## Calling fill

Put the real body back and give `fill` a caller, a morning with two deliveries:

<!-- example: morning.pia -->
```ocaml
let capacity : u16 = 1000

let fill (level : u16) (inflow : u16) : u16
  requires level <= capacity
  ensures result <= capacity
  ensures result >= level
  ensures level + inflow <= capacity ==> result = level + inflow
= if inflow <= capacity - level then level + inflow else capacity

let morning (level : u16) (first : u16) (second : u16) : u16
  requires level <= capacity
  ensures result <= capacity
= fill (fill level first) second
```

```console
$ piac --verify morning.pia
...
morning.pia:13:9: proved: the precondition of 'fill' holds [presburger]
morning.pia:13:3: proved: the precondition of 'fill' holds [presburger]
morning.pia:12:3: proved: the postcondition holds [presburger]
8 proved, 0 failed, 0 skipped
```

Each call must meet what `fill` requires. The inner call does, because `morning` requires the same thing of its own caller. The outer call does, because the inner one promised a level of at most `capacity`. Nothing in that depends on how `fill` does its work, only on what it promises. So you can rewrite the body of `fill` however you like, and as long as its contract still proves, `morning` is still right.

A caller that breaks the contract is told so at the call:

<!-- example: overfull.pia -->
<!-- expect: fail -->
```ocaml
let capacity : u16 = 1000

let fill (level : u16) (inflow : u16) : u16
  requires level <= capacity
  ensures result <= capacity
= if inflow <= capacity - level then level + inflow else capacity

let evening () : u16 = fill 1200 50
```

```console
$ piac --verify overfull.pia
...
overfull.pia:8:24: failed: the precondition of 'fill' holds
...
```

In most languages a function like `fill` starts by checking its arguments, and then has to decide what to do when they are wrong, at three in the morning, with the pump running. Here a program that passes 1200 never gets that far. Since the check can't fail, it isn't in the compiled program either.

## What the proof doesn't know

Pia has proved that the number `fill` returns is never above 1000. It hasn't proved that your tank holds 1000 litres, or that the sensor reads the level correctly. Those facts come from the world, and a program can only state them. The contract is where you state them, so it is the part of the program to read twice.

## Try it

1. Write `drain`, which takes a level and an amount and returns the level after that much water is let out. It should never go below zero, and it should let out the whole amount when there is that much. Write the contract first.
2. Find a silly `drain` that your contract allows, and then strengthen the contract until it doesn't.
3. Change `<=` to `<` in the body of `fill`. Every goal still proves. Work out why before you read on.

The third one has a short answer: when the inflow exactly fills the tank, both branches give `capacity`. The change makes no difference to what `fill` returns, and the proof is how you know.
