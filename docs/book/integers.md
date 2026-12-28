# A number with its limits

In [the last chapter](tank.md) every function that touched the tank's level had to say `requires level <= capacity`. A real controller has dozens of such functions, and someone will forget the line in one of them. The limit belongs to the level itself, so this chapter puts it in the level's type.

## Numbers that must fit

Start with a display that shows how full the tank is, as a percentage. The tank holds 1000 litres, so one percent is 10 litres:

<!-- example: percent.pia -->
<!-- expect: fail -->
```ocaml
let percent (level : u16) : u8 = level / 10
```

```console
$ piac --verify percent.pia
...
percent.pia:1:40: failed: the value fits in u8
  counterexample: level = 5137, value = 513
2 proved, 1 failed, 0 skipped
```

A `u8` is a whole number from 0 to 255, so it has room for any percentage. It has no room for 513, which is what the display would be asked to show if the level were 5137. C would quietly keep the low eight bits and the display would read 1. Pia lets a number move to a smaller type only when it can prove that the number fits.

There are eight sizes to choose from. `u8`, `u16`, `u32` and `u64` hold numbers from zero up, `i8`, `i16`, `i32` and `i64` hold negative ones too, and the digits say how many bits each one takes. None of them is a good description of the level. The level goes from 0 to 1000.

## A type for litres

Pia lets you write that down:

<!-- example: litres.pia -->
```ocaml
let litres = int{0..1000}

let percent (level : litres) : int{0..100} = level / 10

let room (level : litres) : litres = 1000 - level
```

`int{0..1000}` is the type of whole numbers from 0 to 1000, with both ends included. The first line gives it a name with `let`, the same `let` that defines functions, because a type is a value like any other. From here on `litres` and `int{0..1000}` mean the same thing.

```console
$ piac --verify litres.pia
litres.pia:3:52: proved: the divisor is not zero [intervals]
litres.pia:3:52: proved: '/' does not overflow int{0..100} [intervals]
litres.pia:5:43: proved: '-' does not overflow int{0..1000} [intervals]
3 proved, 0 failed, 0 skipped
```

There isn't a `requires` in sight. The type of `level` says what `requires level <= capacity` used to say, and the type of the result says what `ensures` said. The level still takes only two bytes, because Pia stores a range in the smallest machine integer that holds it.

The word in brackets has changed too. In the last chapter it was `presburger`, the part of Pia that solves inequalities. Here it is `intervals`, which only looks at the two ends of each range and is the cheapest proof Pia has. When a fact is about one number and its limits, a type is the shortest way to say it and also the quickest to prove.

## Filling the tank again

With the new type, `fill` becomes:

<!-- example: fill.pia -->
```ocaml
let litres = int{0..1000}

let fill (level : litres) (inflow : u16) : litres =
  let room = 1000 - level in
  if inflow <= room then level + inflow else 1000

let morning (level : litres) (first : u16) (second : u16) : litres =
  fill (fill level first) second
```

`let ... in` names a value for the lines that follow it. The name can't be changed afterwards, and it can't be one that is already taken: if a function `room` were defined above, piac would ask you to pick another name. So a name means one thing wherever you see it, in the code and in the proof.

```console
$ piac --verify fill.pia
fill.pia:4:19: proved: '-' does not overflow int{0..1000} [intervals]
fill.pia:5:32: proved: '+' does not overflow int{0..66535} [intervals]
fill.pia:4:3: proved: the value fits in int{0..1000} [presburger]
3 proved, 0 failed, 0 skipped
```

Look at the second line. `level` is at most 1000 and `inflow` is at most 65535, so Pia gives their sum a type that goes up to 66535. That is more than a `u16` holds, and it doesn't matter, because the sum has a wider type of its own. The limit is checked where the value has to be `litres` again. The third line is that check, and it holds because the addition only happens when `inflow <= room`.

`morning` has no goals at all. It passes `litres` to a function that takes `litres`, and there is nothing left to prove.

## Two tanks

The same rule removes a famous bug. Here is the average level of two tanks:

<!-- example: average.pia -->
<!-- expect: fail -->
```ocaml
let average (a : u16) (b : u16) : u16 = (a + b) / 2
```

```console
$ piac --verify average.pia
average.pia:1:44: failed: '+' does not overflow u16
  counterexample: a = 65535, b = 65535, result = 131070
...
```

The average of two `u16` numbers always fits in a `u16`, but their sum might not. Binary searches in well-used libraries carried this mistake for years, since it only shows when the numbers are very large. Machine types like `u16` keep their size when you add them, so Pia asks for a proof. Ranges grow to hold the answer:

<!-- example: two_tanks.pia -->
```ocaml
let litres = int{0..1000}

let average (a : litres) (b : litres) : litres = (a + b) / 2
```

```console
$ piac --verify two_tanks.pia
two_tanks.pia:3:53: proved: '+' does not overflow int{0..2000} [intervals]
two_tanks.pia:3:58: proved: the divisor is not zero [intervals]
two_tanks.pia:3:58: proved: '/' does not overflow int{0..1000} [intervals]
3 proved, 0 failed, 0 skipped
```

## Readings from outside

A sensor doesn't know about `litres`. It sends a `u16`, and a loose wire can make that anything:

<!-- example: reading.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let fill (level : litres) (inflow : u16) : litres =
  let room = 1000 - level in
  if inflow <= room then level + inflow else 1000

let evening (reading : u16) : litres = fill reading 50
```

```console
$ piac --verify reading.pia
...
reading.pia:7:45: failed: the value fits in int{0..1000}
  counterexample: reading = {{[0-9]+}}, value = {{[0-9]+}}
3 proved, 1 failed, 0 skipped
```

So test the reading, and decide what a bad one means. For a tank that must not overflow, the careful choice is to treat it as full:

<!-- example: reading_checked.pia -->
```ocaml
let litres = int{0..1000}

let fill (level : litres) (inflow : u16) : litres =
  let room = 1000 - level in
  if inflow <= room then level + inflow else 1000

let evening (reading : u16) : litres =
  if reading <= 1000 then fill reading 50 else 1000
```

Inside `then`, Pia knows that `reading <= 1000`, and that is all it needs to accept the reading as `litres`. The test happens once, at the edge of the program where the number arrives. Past that point the type carries the fact, and nothing has to test it again.

## Dividing

Someone wants to know how long the water will last. That is the level divided by the litres used each hour:

<!-- example: hours.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let hours_left (level : litres) (rate : u16) : litres = level / rate
```

```console
$ piac --verify hours.pia
hours.pia:3:63: failed: the divisor is not zero
...
```

On a quiet night the rate is 0, and dividing by zero has no answer. A range can leave zero out. `u16{1..}` is a `u16` that starts at 1 and goes as high as a `u16` can:

<!-- example: hours_left.pia -->
```ocaml
let litres = int{0..1000}

let hours_left (level : litres) (rate : u16{1..}) : litres = level / rate
```

The question of what to say on a quiet night hasn't gone away. It has moved to the caller, who has the rate in hand and can show "not in use" where this function could only have made up a number.

## When you want it to wrap

Some numbers are meant to run past the end. A water meter counts litres as they go by, and after 65535 it starts again from 0, like the dial on an old car. The water used between two readings is their difference, even when the meter has gone round in between:

<!-- example: meter.pia -->
```ocaml
let used (before : u16) (after : u16) : u16 @overflow(wrap)
  ensures before <= after ==> result = after - before
  ensures before > after ==> result = 65536 - before + after
= after - before
```

```console
$ piac --verify meter.pia
meter.pia:2:3: proved: the postcondition holds [smt]
meter.pia:3:3: proved: the postcondition holds [smt]
2 proved, 0 failed, 0 skipped
```

`@overflow(wrap)` says that arithmetic in this function goes round. It takes away the goal that `-` does not overflow, so the contract has to say what you get instead. The first line is the ordinary case. In the second the meter ran from `before` to the end, and then on from 0 to `after`.

Other numbers should stop at the end and stay there. The operator `+|` adds and stops at the largest number its type holds, so a count of alarms that has reached 255 stays at 255:

<!-- example: alarms.pia -->
```ocaml
let one_more (alarms : u8) : u8 = alarms +| 1
```

Both are written where a reader will see them. A plain `+` in a function that doesn't say `@overflow` has been proved not to overflow.

## What a type can't say

A range knows about one number at a time. This `fill` has the right type, and it proves without a single goal:

<!-- example: fill_empty.pia -->
```ocaml
let litres = int{0..1000}

let fill (level : litres) (inflow : u16) : litres = 0
```

It is the silly tank from the last chapter, back again. That no water goes missing is a fact about the level before, the inflow and the level after, all together, and it takes a contract to say it:

<!-- example: fill_kept.pia -->
```ocaml
let litres = int{0..1000}

let fill (level : litres) (inflow : u16) : litres
  ensures result >= level
  ensures level + inflow <= 1000 ==> result = level + inflow
= let room = 1000 - level in
  if inflow <= room then level + inflow else 1000
```

Put a limit on one number in its type, and keep contracts for how numbers relate to each other. The contracts get shorter, and what is left in them is the part worth reading.

## Try it

1. Rewrite `drain` from the last chapter with `litres`. Which lines of its contract can you delete, and which must stay?
2. Write `next`, which takes the level, an inflow and an outflow, all in `litres`, and returns the new level when both happen at once. Neither end of the range may be passed. Look at the type Pia gives to `level + inflow` in the report.
3. Remove `@overflow(wrap)` from `used` and read the counterexample. What happened to the meter?
