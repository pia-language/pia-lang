# When things go wrong

A contract covers mistakes in the program. It doesn't cover a wire that has come loose. The sensor can go quiet, the valve can stick, and no proof will stop either of them. What a proof can do is make sure that the program has an answer for it.

## A number that means "broken"

The level arrives from the sensor as a raw 16-bit number. A number above 1000 means that something is wrong. `convert` has to return a `litres` whatever happens, so its author picks one:

<!-- example: zero_for_broken.pia -->
```ocaml
let litres = int{0..1000}

let convert (raw : u16) : litres = if raw > 1000 then 0 else raw

let needs_water (raw : u16) : bool = convert raw < 900
```

Everything proves. Then one night the sensor fails on a full tank. `convert` says 0, `needs_water` says yes, and the valve opens.

The mistake isn't in the choice of 0. Any number would do harm somewhere, because a `litres` has no way to say "I don't know". The last chapters showed what to do when a type can't say what you mean.

## A result

`result` is a variant from the language itself, with two cases. `Ok` holds the answer, and `Err` holds what went wrong, in a type that you choose:

<!-- example: ignored_error.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let sensor_error = type | NoSignal | TooHigh of u16

let convert (raw : u16) : result litres sensor_error
  ensures (match result with | Ok level -> level = raw | Err _ -> true)
= if raw = 0xFFFF then Err NoSignal
  else if raw > 1000 then Err (TooHigh raw)
  else Ok raw

let needs_water (raw : u16) : bool = convert raw < 900
```

This sensor sends `0xFFFF` when it has nothing to say. The `ensures` promises that a good answer is the number that came in. The word `result` appears twice here with two meanings: after the colon it is the type, and in the `ensures` it is the value that the function returns, as it always was.

`needs_water` is as it was before, and now it isn't accepted:

```console
$ piac --verify ignored_error.pia
ignored_error.pia:11:50: error: '<' compares two values of one type, found result<int{0..1000}, sensor_error> and i32
...
```

You can't compare a `result` with 900, because there may be no level in it. You have to look first:

<!-- example: needs_water.pia -->
```ocaml
let litres = int{0..1000}

let sensor_error = type | NoSignal | TooHigh of u16

let convert (raw : u16) : result litres sensor_error
  ensures (match result with | Ok level -> level = raw | Err _ -> true)
= if raw = 0xFFFF then Err NoSignal
  else if raw > 1000 then Err (TooHigh raw)
  else Ok raw

let needs_water (raw : u16) : bool =
  match convert raw with
  | Ok level -> level < 900
  | Err _ -> false
```

With a broken sensor the tank gets no water. That may or may not be what the town wants, but somebody decided it, and you can see where.

## Passing it on

Often a function can't do anything useful about an error, and its caller might. The tank now has two sensors, and we want their average. A `?` after a call means "if this is an `Err`, return it from here, and otherwise give me what is in the `Ok`":

<!-- example: average.pia -->
```ocaml
let litres = int{0..1000}

let sensor_error = type | NoSignal | TooHigh of u16

let convert (raw : u16) : result litres sensor_error
  ensures (match result with | Ok level -> level = raw | Err _ -> true)
= if raw = 0xFFFF then Err NoSignal
  else if raw > 1000 then Err (TooHigh raw)
  else Ok raw

let average (left : u16) (right : u16) : result litres sensor_error =
  let a = convert left? in
  let b = convert right? in
  Ok ((a + b) / 2)
```

`a` and `b` are plain `litres`, and the last line is only reached when both calls went well. Every place where the function can stop early has a `?` in it, and the type says that it can stop. If `average` promised a plain `litres`, the `?` would be an error.

## Dealing with it

Somewhere the errors have to be dealt with. `handle` goes after a body and takes whatever the `?`s in it let through. Here the author thought of only one:

<!-- example: half_handled.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let valve = type | Shut | Filling of int{1..50}

let sensor_error = type | NoSignal | TooHigh of u16

let convert (raw : u16) : result litres sensor_error
  ensures (match result with | Ok level -> level = raw | Err _ -> true)
= if raw = 0xFFFF then Err NoSignal
  else if raw > 1000 then Err (TooHigh raw)
  else Ok raw

let decide (left : u16) (right : u16) : valve =
  let a = convert left? in
  let b = convert right? in
  if a < 900 && b < 900 then Filling 10 else Shut
handle
| NoSignal -> Shut
```

```console
$ piac --verify half_handled.pia
half_handled.pia:14:23: error: this '?' can raise TooHigh, which no arm of the handler at 17:1 takes; add an arm for each, or a catch-all '| e -> ...'
...
```

It is the same rule as for `match`: every case, or it isn't compiled. `decide` returns a plain `valve`, so once it has an arm for both errors, its callers never hear of a sensor error again. We can also promise the thing that went wrong that night, that a bad reading never opens the valve:

<!-- example: decide.pia -->
```ocaml
let litres = int{0..1000}

let valve = type | Shut | Filling of int{1..50}

let sensor_error = type | NoSignal | TooHigh of u16

let convert (raw : u16) : result litres sensor_error
  ensures (match result with | Ok level -> level = raw | Err _ -> true)
= if raw = 0xFFFF then Err NoSignal
  else if raw > 1000 then Err (TooHigh raw)
  else Ok raw

let decide (left : u16) (right : u16) : valve
  ensures left > 1000 || right > 1000 ==>
    (match result with | Shut -> true | Filling _ -> false)
= let a = convert left? in
  let b = convert right? in
  if a < 900 && b < 900 then Filling 10 else Shut
handle
| NoSignal -> Shut
| TooHigh _ -> Shut
```

This proves, and it needs the `ensures` on `convert` to do it. Without that, `Ok` could hold any level at all, and the promise about the raw number would have nothing to stand on.

## Cleaning up on the way out

Each `?` is a way out of the function, and ways out are where things get left open. The supply valve from the last chapter can now fail to open, and we want to know how much the level rose while it was running:

<!-- example: left_open.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let sensor_error = type | NoSignal | TooHigh of u16

let convert (raw : u16) : result litres sensor_error
= if raw = 0xFFFF then Err NoSignal
  else if raw > 1000 then Err (TooHigh raw)
  else Ok raw

let supply = type { rate : int{1..50} } @linear

let valve_error = type | Stuck

let open_supply (rate : int{1..50}) (works : bool) : result supply valve_error =
  if works then Ok { rate = rate } else Err Stuck

let close_supply (s : moved supply) : unit = let { rate } = s in ()

let rise (before : u16) (after : u16) (works : bool)
  : result litres (sensor_error | valve_error) =
  let first = convert before? in
  let s = open_supply 10 works? in
  let last = convert after? in
  close_supply s;
  Ok (if last > first then last - first else 0)
```

`sensor_error | valve_error` is a type with the cases of both, since either kind can come out of this function. Can you see the bug?

```console
$ piac --verify left_open.pia
left_open.pia:22:3: error: 's' has the @linear type supply, so it must be consumed on every path out of its scope, by passing it as 'moved' or returning it; it is consumed on only some paths
...
```

If the second reading fails, its `?` leaves with the supply running. We can't put `close_supply` before that line, because the reading has to be taken first. `defer` is for this. It takes a call and runs it on the way out, whichever way that is:

<!-- example: rise.pia -->
```ocaml
let litres = int{0..1000}

let sensor_error = type | NoSignal | TooHigh of u16

let convert (raw : u16) : result litres sensor_error
= if raw = 0xFFFF then Err NoSignal
  else if raw > 1000 then Err (TooHigh raw)
  else Ok raw

let supply = type { rate : int{1..50} } @linear

let valve_error = type | Stuck

let open_supply (rate : int{1..50}) (works : bool) : result supply valve_error =
  if works then Ok { rate = rate } else Err Stuck

let close_supply (s : moved supply) : unit = let { rate } = s in ()

let rise (before : u16) (after : u16) (works : bool)
  : result litres (sensor_error | valve_error) =
  let first = convert before? in
  let s = open_supply 10 works? in
  defer close_supply s;
  let last = convert after? in
  Ok (if last > first then last - first else 0)
```

Write the `defer` on the line after you get the thing, and you can stop thinking about it. If there are several, the last one runs first, so things are closed in the opposite order to how they were opened. There is also `defer?`, for a cleanup that can itself fail, and it makes sure that neither error hides the other.

## All the way up

If nobody handles an error, it reaches `main`:

<!-- example: night.pia -->
```ocaml
let litres = int{0..1000}

let sensor_error = type | NoSignal | TooHigh of u16

let convert (raw : u16) : result litres sensor_error
= if raw = 0xFFFF then Err NoSignal
  else if raw > 1000 then Err (TooHigh raw)
  else Ok raw

let main () : result u8 sensor_error =
  let level = convert 2000? in
  Ok (if level < 900 then 0 else 2)
```

Run it, and it stops with a line that names the error:

```text
pia: main failed: TooHigh
```

The exit status is 1, so a script that started the program can tell too. This is what happened in the first chapter when there was no room for `print` to write.

## An error or a requirement?

`fill` in chapter 2 had `requires level <= capacity`. It could have returned a `result` with an error for a level that is too high. Which is better?

Ask whether the caller could have known. A caller that has the level and the capacity can compare them, so a `requires` is right, and a program that gets it wrong is never built. Nobody can know ahead of time whether a sensor will answer, so that has to be a `result`.

If you make everything a `result`, callers fill up with arms for things that can't happen. If you put a `requires` on something the caller can't know, they have no way to prove it. In most programs the errors live at the edges, where the outside world comes in, and the middle is all contracts.

## Try it

1. Add a case `TooLow of u16` to `sensor_error`, for readings below 5, which this tank never has. Which functions stop compiling, and which don't? Why?
2. Write `level_now`, which takes the readings of a main sensor and a spare one. It uses the spare only when the main sensor sends no signal.
3. Take the `defer` out of `rise`, and make the program right without it. How many places need a `close_supply`?
