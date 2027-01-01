# What a type has to promise

In the last chapter, `largest` didn't compile. It compared two values of a type it knew nothing about, and Pia asked what `>` was supposed to mean for them. This chapter answers that. A function can say what it needs from a type, and a type can show that it has it.

## Asking for a comparison

A *concept* is a list of what a type must provide. This one asks for a single function:

<!-- example: no_laws.pia -->
<!-- expect: fail -->
```ocaml
let meta Ranked (t : type) : concept = sig
  let below : (a : t) -> (b : t) -> bool
end

let largest (t : type where Ranked t) (values : [t]) : t
  requires len values > 0
  ensures forall (k in 0 .. len values). below result values.[k] = false
= let top : mutable t = values.[0] in
  for i in 1 .. len values
    invariant forall (k in 0 .. i). below top values.[k] = false
  do
    if below top values.[i] then top <- values.[i]
  done;
  top
```

`(t : type where Ranked t)` says that `largest` works for any type with a `below`. Inside, `below` can now be called. The contract is the one from `highest`, in new words: the result isn't below any of the values.

```console
$ piac --verify no_laws.pia
...
no_laws.pia:10:5: failed: the loop invariant holds on entry [generic]
  counterexample: k = 0, below top values.[k] = true, len values = 1
...
no_laws.pia:10:5: failed: the loop invariant holds after each iteration [generic]
...
4 proved, 2 failed, 0 skipped
```

The first counterexample is strange, and worth understanding. There is one value, `top` is that value, and `below top top` is true. What sort of comparison says that a thing is below itself? A bad one, but the concept doesn't rule it out. All it asks for is a function that takes two values and returns a `bool`. One that always says true will do.

## Laws

What did you assume about `below` when you read the loop? Probably these two things:

- If `a` is below `b`, then `b` isn't below `a`.
- If `b` isn't below `a`, and `c` isn't below `b`, then `c` isn't below `a`.

Write them into the concept. A fact that every type has to prove about its functions is called a *law*:

<!-- example: laws.pia -->
```ocaml
let meta Ranked (t : type) : concept = sig
  let below : (a : t) -> (b : t) -> bool

  let lemma one_way (a : t) (b : t)
    requires below a b
    ensures below b a = false

  let lemma passes_on (a : t) (b : t) (c : t)
    requires below b a = false && below c b = false
    ensures below c a = false
end

let largest (t : type where Ranked t) (values : [t]) : t
  requires len values > 0
  ensures forall (k in 0 .. len values). below result values.[k] = false
= let top : mutable t = values.[0] in
  for i in 1 .. len values
    invariant forall (k in 0 .. i). below top values.[k] = false
  do
    if below top values.[i] then top <- values.[i]
  done;
  top

let litres = type int{0..1000}

let below (a : litres) (b : litres) : bool
  ensures result <==> u32 a < u32 b
= u32 a < u32 b

let highest (levels : [litres]) : litres
  requires len levels > 0
  ensures forall (k in 0 .. len levels). u32 levels.[k] <= u32 result
= largest levels
```

`largest` proves now, for every type that keeps the two laws. You don't declare anywhere that `litres` is `Ranked`. It has a `below` of the right type, and when `highest` calls `largest`, Pia checks the laws for it:

```console
$ piac --verify laws.pia
...
laws.pia:26:1: proved: the law 'one_way' of Ranked<litres> holds [presburger]
laws.pia:26:1: proved: the law 'passes_on' of Ranked<litres> holds [presburger]
laws.pia:13:1: proved: 'largest<litres>' is an instance of the generic proof of 'largest' [generic]
14 proved, 0 failed, 0 skipped
```

Look at `highest` too. Its contract talks about litres and `<=`, and it follows from what `largest` promises and what `below` says about itself.

## A comparison with a mistake in it

Somebody writes `<=` where `<` should be:

<!-- example: not_below.pia -->
<!-- expect: fail -->
```ocaml
let meta Ranked (t : type) : concept = sig
  let below : (a : t) -> (b : t) -> bool

  let lemma one_way (a : t) (b : t)
    requires below a b
    ensures below b a = false

  let lemma passes_on (a : t) (b : t) (c : t)
    requires below b a = false && below c b = false
    ensures below c a = false
end

let larger (t : type where Ranked t) (a : t) (b : t) : t =
  if below a b then b else a

let litres = type int{0..1000}

let below (a : litres) (b : litres) : bool
  ensures result <==> u32 a <= u32 b
= u32 a <= u32 b

let higher (a : litres) (b : litres) : litres = larger a b
```

```console
$ piac --verify not_below.pia
...
not_below.pia:{{[0-9]+}}:1: failed: the law 'one_way' of Ranked<litres> holds
  counterexample: a.raw#litres = {{[0-9]+}}, b.raw#litres = {{[0-9]+}}
...
```

The two numbers in the counterexample are the same. Of two equal levels, this `below` says that each is below the other.

You may know this mistake. Sorting functions in many languages take a comparison from you, and their manuals say that it must be consistent. If it isn't, the sort may return the wrong order, or read past the end of the array, and it does so on some inputs and not on others. Here the manual's sentence is a law, and the comparison is refused before anything is sorted.

## Any kind of sensor

Concepts are also how you leave room for parts that you don't know yet. The town has tanks with two kinds of sensor. One is a float on an arm, and the other measures pressure at the bottom. The controller doesn't care which, as long as it gets a level and an idea of how far off that may be:

<!-- example: sensors.pia -->
```ocaml
let litres = int{0..1000}

let meta Sensor (t : type) : concept = sig
  (** The level, as far as this sensor can tell. *)
  let level : (s : t) -> litres

  (** How far off the level may be, either way. *)
  let margin : (s : t) -> int{0..50}
end

(** Is there room for 10 litres more, even if the sensor is off? *)
let has_room (t : type where Sensor t) (s : t) : bool
  ensures result ==> level s + margin s + 10 <= 1000
= level s + margin s + 10 <= 1000

let float_arm = type { degrees : int{0..90} }
let level (s : float_arm) : litres = s.degrees * 11
let margin (s : float_arm) : int{0..50} = 20

let pressure = type { millibar : int{0..100} }
let level (s : pressure) : litres = s.millibar * 10
let margin (s : pressure) : int{0..50} = 5

let both_have_room (left : float_arm) (right : pressure) : bool =
  has_room left && has_room right
```

There are two functions called `level`, and that is allowed, because their parameters have different types. Pia picks the one that fits.

`has_room` was written and proved without either sensor. When a third kind arrives, its maker writes a `level` and a `margin`, and the controller stays as it is. If they forget the `margin`, they are told so:

```text
error: pressure does not meet Sensor: no function 'margin : pressure -> int{0..50}'
```

The types do some of the promising here. A sensor that could be 80 litres off has no way to say so through `int{0..50}`, and that is the right conversation to have before it is bolted to the tank.

## A part that doesn't fit

Sometimes a type has what you need under another name, or comes from a package you can't change. An *adapter* says how it meets the concept:

<!-- example: adapter.pia -->
```ocaml
let litres = int{0..1000}

let meta Sensor (t : type) : concept = sig
  let level : (s : t) -> litres
  let margin : (s : t) -> int{0..50}
end

let has_room (t : type where Sensor t) (s : t) : bool
  ensures result ==> level s + margin s + 10 <= 1000
= level s + margin s + 10 <= 1000

(** From another maker: how far down the water is, in centimetres. *)
let sonar = type { down : u8 }

let adapter from_the_lid : Sensor sonar = struct
  let level (s : sonar) : litres =
    if s.down <= 200 then 1000 - 5 * s.down else 0

  let margin (s : sonar) : int{0..50} = 10
end

let sonar_has_room (s : sonar) : bool = has_room s
```

The functions in an adapter are used only where somebody asks for a `Sensor`, so they don't get in the way of anything that `sonar` can already do. If a concept has laws, they are proved for the adapter as they are for anyone.

## When you don't know until it runs

In `both_have_room`, the compiler can see which sensor is which. It makes a `has_room` for each, and the calls are as fast as if you had written two functions. That covers more programs than you might think.

It doesn't cover a list of sensors of different kinds, read from a file when the program starts. For that there is `box Sensor`, which holds a value of any type that meets the concept and finds the right `level` while the program runs. What you can prove about it is what the concept says, and nothing about the sensor inside. [Sensors of different kinds](mixed.md) shows how to make one, after the chapter on memory.

## Try it

1. Give `valve` a `below`, so that `largest` finds the one that fills fastest. Where do `Shut` and `Draining` go? See whether the laws agree with you.
2. Write `below` for a record with a level and a name, that looks only at the level. Do the laws hold? Two values can be different with neither below the other, so what does `largest` promise about them?
3. Add a law to `Sensor`: that the level and the margin together never come to more than 1050. Which sensors keep it? Is it worth having, or does a type already say it?
