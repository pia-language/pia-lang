# Nearly equal

Every number in this book so far has been a whole one. A tank holds so many litres, a sensor reads so many degrees, and when we said that two things were equal, they were.

Then the town buys a flow meter. It sits in the pipe and says how fast the water is moving, in litres a second, and what it says is something like 12.7. For numbers like that there are *floats*. `f64` is the one you'll usually want, and `f32` is half the size and less exact. A float always has a point in it, so you write `2.0` and not `2`.

Floats are where a lot of careful programs go quietly wrong. In this chapter we see how, and what Pia lets you say about it.

## A tenth is not a tenth

Start with something too easy to get wrong:

<!-- example: sum.pia -->
<!-- expect: fail -->
```ocaml
(** A tenth of a litre, and then two tenths. *)
let flowed () : f64
  ensures result = 0.3
= 0.1 + 0.2
```

```console
$ piac --verify sum.pia
sum.pia:3:3: failed: the postcondition holds
0 proved, 1 failed, 0 skipped
```

Let's ask for the sum itself:

<!-- repl: tenths.pia -->
```ocaml
let sum : f64 = 0.1 + 0.2
```

```console
$ pia repl < tenths.pia
sum : f64 = 0.30000000000000004
```

A float is kept in binary, with room for a fixed number of digits, and in binary a tenth goes on for ever, the way a third does in decimal. So `0.1` is the float nearest to a tenth. Adding two floats gives a number that may not fit either, and that gets rounded to the nearest one that does. Nothing is broken here. Each step is as good as it can be, and it's still not exact.

So don't ask whether a float is equal to something. Ask whether it's close:

<!-- example: close.pia -->
```ocaml
(** A tenth of a litre, and then two tenths. *)
let flowed () : f64
  ensures result ~= 0.3 within 0.000001
= 0.1 + 0.2
```

Read `a ~= b within c` as "a is a proper number, and no further than `c` from `b`". That one proves.

## Not a number

"A proper number" sounds like a strange thing to insist on. Here's why. The controller wants whole litres, so it converts what the meter says:

<!-- example: whole.pia -->
<!-- expect: fail -->
```ocaml
(** Whole litres a second, from the flow meter. *)
let whole (flow : f64) : u16
= if flow < 0.0 then 0
  else if flow > 50.0 then 50
  else u16 flow
```

`u16 flow` drops what comes after the point. It only makes sense when the number fits in a `u16`, so we've made sure of that first. Less than nothing becomes nothing, and more than 50 becomes 50. What else is there?

```console
$ piac --verify whole.pia
whole.pia:5:8: failed: the float is a number that fits in u16 when truncated
  counterexample: flow = nan
0 proved, 1 failed, 0 skipped
```

`nan` means "not a number". It's a float like any other as far as the machine is concerned, and it's what you get from a sum that has no answer, such as zero divided by zero. Every comparison with it is false. It isn't less than nothing, it isn't more than 50, and so it walks through both of our checks and out at the other end.

Turn the question round. Don't ask whether the number is bad. Ask whether it's good:

<!-- example: whole_checked.pia -->
```ocaml
(** Whole litres a second, from the flow meter. *)
let whole (flow : f64) : u16
= if flow >= 0.0 && flow <= 50.0 then u16 flow else 0
```

Now `nan` fails the test and ends up in the `else`, with everything else that we don't understand.

## What it should have been

To say how far off an answer is, you need to be able to say what the right answer was. `to_real x` is the exact value of a float, as a number with no rounding at all. Such a number has the type `real`. No machine can keep one, so, like a spec function, it's there for the proof only.

<!-- example: poured.pia -->
```ocaml
(** The litres that come through in some seconds. *)
let poured (flow : f64) (secs : f64) : f64
  requires flow ~= 25.0 within 25.0
  requires secs ~= 30.0 within 30.0
  ensures result ~= to_real flow * to_real secs within 0.000001
= flow * secs
```

The code multiplies floats. The contract multiplies real numbers, and says that the two come out within a millionth of a litre. The `requires` lines give both numbers a size, and they have to, because the rounding gets bigger as the number does.

Where does the millionth come from? I made it up. It's small enough not to matter for a tank, and far bigger than the real error. That's a good way to choose one. If you would rather know what the error can be, leave out `within` and its number, and Pia works out a bound from the code. It can do that for a body made of `+`, `-` and `*`.

## The meter that stopped

There's a dial on the pipe that counts all the litres that ever went through. Each time a tenth of a litre goes by, it adds that to the total. It's an old one, with an `f32` inside. Here it is late in its life:

<!-- repl: dial.pia -->
```ocaml
let total : f32 = 2097152.0
total + 0.1
```

```console
$ pia repl < dial.pia
total : f32 = 2097152.0
- : f32 = 2097152.0
```

It has stopped. An `f32` has room for about seven digits, and at two million litres all of them are in use. The nearest float to the sum is the one that we started with. Each tenth of a litre from now on is rounded away, for ever, and no error is ever reported.

Say what a dial is for, and Pia finds it:

<!-- example: dial32.pia -->
<!-- expect: fail -->
```ocaml
(** Another tenth of a litre went through. *)
let tick (total : f32) : f32
  requires 0.0 <= total && total <= 10000000.0
  ensures to_real result > to_real total
= total + 0.1
```

```console
$ piac --verify dial32.pia
dial32.pia:4:3: failed: the postcondition holds
...
0 proved, 1 failed, 0 skipped
```

Be careful with the counterexample that's printed there. Where `to_real` is involved, Pia reasons from how large a rounding error can be, and not digit by digit. So the goal failed for a good reason, but the number shown for `total` may not be one that gets stuck ([#2548](https://github.com/pia-language/pia-lang/issues/2548)).

With an `f64` the same ten million litres are no trouble:

<!-- example: dial64.pia -->
```ocaml
(** Another tenth of a litre went through. *)
let tick (total : f64) : f64
  requires 0.0 <= total && total <= 10000000.0
  ensures to_real result > to_real total
= total + 0.1
```

## Small errors, many times

One rounding is nothing. The program doesn't round once, though. It adds up the flow every second, and each sum starts from one that was already a bit off.

You know what to do about a loop: say what's true each time round. What's true here is that the total is close to what it should be, and that the gap may have grown with every step.

<!-- example: hour.pia -->
```ocaml
(** What has really come through after some seconds. *)
let spec exact (flow : real) (secs : int) : real
  decreases secs
= if secs <= 0 then 0.0 else exact flow (secs - 1) + flow

(** The same, added up by the program, for up to an hour. *)
let in_time (flow : f64) (secs : int{0..3600}) : f64
  requires flow ~= 25.0 within 25.0
  ensures result ~= exact (to_real flow) secs within 0.0001
= let total : mutable f64 = 0.0 in
  for i in 0 .. secs
    invariant total ~= exact (to_real flow) i within 0.00000002 * real i
    invariant 0.0 <= exact (to_real flow) i && exact (to_real flow) i <= 50.0 * real i
  do
    total <- total + flow
  done;
  total
```

`exact` is the answer with no rounding. The first invariant says that after `i` steps the total is off by at most `i` small amounts. The second says how big the answer can be, which Pia needs for the same reason as before: the size of a number decides how much is lost when it's rounded.

After an hour that's 3600 small amounts, and together they come to less than a tenth of a millilitre.

Could the first invariant just say `within 0.0001`, like the `ensures`? No. If all you know is that the total is off by no more than that, then after one more rounding it could be off by a little more, and the invariant isn't true any longer. The tolerance has to have room to grow.

## Keep the tank in whole numbers

The best thing to do with a rounding error is not to have one. The meter speaks in floats, and we can't change that. But nothing says that the tank has to. Convert once, at the edge, in a unit that's fine enough, and count from there in integers:

<!-- example: edge.pia -->
```ocaml
(** What the meter says, in whole millilitres a second. *)
let millilitres (flow : f64) : u16
  requires 0.0 <= flow && flow <= 50.0
  ensures real result <= to_real flow * 1000.0 + 0.001
  ensures to_real flow * 1000.0 - 1.001 <= real result
= u16 (flow * 1000.0)
```

`real result` is an integer seen as a real number, so that the two can be compared. The contract says that we never count more water than the meter saw, apart from a hair, and that we lose at most about a millilitre each time. After that, sums are exact, `=` means what it says, and everything in the chapters before this one works.

That's why our tank has been counting in litres all along.

## Which one to use

- For things you count, and for totals that must be right, use integers in a small enough unit.
- For things you measure, and for sums with them, use `f64`. Take `f32` when you have a great many of them, or when a device insists.
- Never write `=` between a float and what you hope it is. Write `~= ... within`, and pick a tolerance that means something in litres.
- Check that a float is in the range you want, and not that it's outside the ones you don't. Then `nan` can't get through.
- In a loop, let the tolerance grow with the number of steps.

For long lists of `f32`, the library has sums and products with their errors already proved, in [`Pia.Float.Error`](../library.md#numerics).

## Try it

1. Change the tolerance in `close.pia` to `0.0`. Does it still prove?
2. Write `mean`, which takes two flows and gives the one halfway between them. What do you have to require, and how close can you promise to be?
3. In `dial32.pia`, bring the limit of ten million down until it proves. How far do you have to go, and how does that compare with the place where the dial stopped?
4. Make `in_time` work for a whole day, 86400 seconds. Which goal fails, and what do you change?

We can now promise that an answer is right, or nearly right. The next promise is about when it arrives.
