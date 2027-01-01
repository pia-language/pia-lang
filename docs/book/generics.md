# Once for every type

The controller has started to repeat itself. It keeps the last hour of levels, the last hour of valve settings and the last hour of temperatures, and there are three functions that each move everything along by one. This chapter is about writing such a function once, and proving it once. It starts with the opposite problem, which is two types that are so alike that the program mixes them up.

## Two kinds of number

Here is a small piece of planning. How full will the tank be after some minutes of filling?

<!-- example: swapped.pia -->
```ocaml
let litres = int{0..1000}
let minutes = int{0..60}

(** The level after filling at 10 litres a minute. *)
let after (level : litres) (time : minutes) : litres
  requires level + 10 * time <= 1000
  ensures result = level + 10 * time
= level + 10 * time

let tonight () : litres =
  let level = 20 in
  let time = 45 in
  after time level
```

Every goal proves. Now look at the last line. The level and the time are the wrong way round. The tank will hold 470 litres, and `tonight` says 245.

Pia couldn't have known. `litres` and `minutes` are names for ranges of whole numbers, 45 is a fine number of litres, and 20 is a fine number of minutes. To tell them apart, they have to be types of their own, and the word `type` in front does that:

<!-- example: distinct.pia -->
<!-- expect: fail -->
```ocaml
let litres = type int{0..1000}
let minutes = type int{0..60}

(** The level after filling at 10 litres a minute. *)
let after (level : litres) (time : minutes) : litres
  requires u32 level + 10 * u32 time <= 1000
  ensures u32 result = u32 level + 10 * u32 time
= litres (u32 level + 10 * u32 time)

let tonight () : litres =
  let level = litres 20 in
  let time = minutes 45 in
  after time level
```

```console
$ piac --verify distinct.pia
distinct.pia:13:9: error: expected litres, found minutes
...
```

A type like this is called *distinct*. `litres 20` makes one from a number, and `u32 level` gets the number back. When the program runs, a `litres` is still only a number, and the conversions cost nothing.

Writing `u32` everywhere is a bit much, and it is too strict: adding litres to litres makes sense. You choose what a distinct type can do with `@derive`:

<!-- example: derived.pia -->
```ocaml
let litres = type int{0..1000} @derive(eq, ord, add)

let pour (level : litres) (amount : litres) : litres
  requires u32 level + u32 amount <= 1000
  ensures u32 result = u32 level + u32 amount
= level + amount

let higher (a : litres) (b : litres) : litres = if a > b then a else b
```

`eq` gives `=`, `ord` gives `<` and the others, and `add` gives `+` and `-`. There is no way to multiply two of them, since litres times litres isn't anything you'd keep in a tank.

Is it worth the trouble? For a number that stays inside one small function, no. For one that travels through the program beside others of its kind, nearly always.

## The same function again

The display shows the last hour, one level for each minute. Every minute the oldest level falls off at the front, the others move along, and the newest goes in at the end. Then somebody wants the same for the valve. The two functions would be the same but for one word, so we make that word a parameter:

<!-- example: slide.pia -->
```ocaml
let slide (t : type) (kept : inout mutable [t]) (newest : t) : unit
  requires len kept > 0
  ensures kept.[len kept - 1] = newest
  ensures forall (k in 0 .. len kept - 1). kept.[k] = old kept.[k + 1]
= for i in 0 .. len kept - 1
    invariant forall (k in 0 .. i). kept.[k] = old kept.[k + 1]
    invariant forall (k in i .. len kept). kept.[k] = old kept.[k]
  do kept.[i] <- kept.[i + 1] done;
  kept.[len kept - 1] <- newest

let litres = type int{0..1000}

let valve = type | Shut | Filling of int{1..50} | Draining of int{1..50}

let note_level (levels : inout mutable [litres]) (now : litres) : unit
  requires len levels = 60
= slide levels now

let note_valve (valves : inout mutable [valve]) (now : valve) : unit
  requires len valves = 60
= slide valves now
```

`(t : type)` says that `slide` works for any type, which it calls `t`. You don't pass the type when you call it, because Pia sees from `levels` what `t` must be. A function like this is *generic*.

The report has something new in it:

```console
$ piac --verify slide.pia
slide.pia:5:26: proved: '-' does not overflow usize [generic]
...
slide.pia:3:3: proved: the postcondition holds [generic]
slide.pia:4:3: proved: the postcondition holds [generic]
...
slide.pia:1:1: proved: 'slide<litres>' is an instance of the generic proof of 'slide' [generic]
slide.pia:1:1: proved: 'slide<valve>' is an instance of the generic proof of 'slide' [generic]
18 proved, 0 failed, 0 skipped
```

`[generic]` means that the goal was proved for every type there could be, before anybody had chosen one. The last two lines say that `slide` for litres and `slide` for valves need no proof of their own. Use it with a third type, or a thirtieth, and there is nothing more to prove about the loop. Each of them is still compiled for its own type, so a generic function runs as fast as the ones you would have written by hand.

If you know templates in C++, this is the difference. A template is checked when someone uses it, and the error appears in their code. Here the mistake is found in yours.

## What you don't know about `t`

A proof for every type can only use what is true of every type. Try to find the largest value:

<!-- example: largest.pia -->
<!-- expect: fail -->
```ocaml
let largest (t : type) (values : [t]) : t
  requires len values > 0
= let top : mutable t = values.[0] in
  for i in 1 .. len values do
    if values.[i] > top then top <- values.[i]
  done;
  top
```

```console
$ piac --verify largest.pia
largest.pia:5:19: error: '>' is not defined for every 't'; a generic body can use only what its constraints promise
...
```

What would `>` mean for two valves? `slide` never asked, since all it does is move values from one place to another. `largest` needs to compare them, and it has to say so, along with what it expects of a comparison. That is what the next chapter is about.

## Types that take types

Types can have parameters too. You have been using one: `result litres sensor_error` is `result` with two types filled in. Here is a value with the minute of the day at which it was measured:

<!-- example: stamped.pia -->
```ocaml
let minutes = type int{0..1439} @derive(ord)

let stamped (t : type) = type { at : minutes; value : t }

let later (t : type) (a : stamped t) (b : stamped t) : stamped t
  ensures result = a || result = b
  ensures u32 result.at >= u32 a.at && u32 result.at >= u32 b.at
= if a.at > b.at then a else b

let litres = type int{0..1000}

let level_now (left : stamped litres) (right : stamped litres) : litres =
  (later left right).value
```

`later` compares the times, which it may, because it knows what those are. The values it only passes along.

With `stamped` and `slide` you have an hour of valve settings that each know their time, `[stamped valve]`, and nobody had to write anything for it.

## Text that is known in advance

A function can also be made once for each piece of text. The alarms go to an operator's pager, and the town has a rule: what an alarm says must be written in the program, and never put together from something that came in over the network.

<!-- example: alarm.pia -->
<!-- expect: fail -->
```ocaml
let alarm (what : literal) : literal = "ALARM: " ++ what ++ "\n"

let stuck () : [u8] = alarm "the valve is stuck"

let forward (message : [u8]) : [u8] = alarm message
```

```console
$ piac --verify alarm.pia
alarm.pia:5:45: error: 'alarm' makes a string literal from others, but this text is known only when the program runs
...
```

A `literal` is text that stands in the source. You can use one wherever a `[u8]` is wanted, and never the other way round, so `forward` breaks the town's rule and isn't compiled. `++` joins literals while the program is being compiled, so `stuck` gives back one finished text and does no work when it runs.

The idea is the same as at the start of the chapter. `literal` and `[u8]` are both bytes, as litres and minutes are both numbers. Giving one of them a type of its own turns a rule that people have to remember into one that the compiler checks.

## Try it

1. Give `tonight` the right order in `distinct.pia`. Then change `minutes` to hold up to a day, and see which goal asks you to think again.
2. Write `swap`, which exchanges two elements of a slice of any type. What should it promise about the elements it doesn't touch?
3. Write `newest`, which takes a slice of `stamped t` and returns the one with the latest time. Which of the promises of `highest`, from the chapter on loops, carry over?
