# States that cannot exist

The controller has to remember more than the level. Water comes in through a valve and goes out through another, and the program must know which one is open. This chapter is about choosing types for facts like these, so that the situations you never want can't be written down at all.

## Two switches

A *record* keeps several values together under one name, each in a field of its own. Here is a first try at the whole controller:

<!-- example: switches.pia -->
```ocaml
let litres = int{0..1000}

let controller = type { level : litres; filling : bool; draining : bool }

let start () : controller = { level = 1000; filling = true; draining = true }
```

`controller.level` is a number, and the other two fields are true or false. A record is made by giving every field a value between braces, and `c.level` reads a field of a record `c`.

Look at what `start` returns. The tank is full, water is coming in, and water is going out. Nobody wants that, and `piac` accepts it without a word:

```console
$ piac --verify switches.pia
0 proved, 0 failed, 0 skipped
```

There was nothing to prove, because nothing in the type says that it is wrong. Every function that takes a `controller` now has to wonder what to do when both switches are on, and sooner or later two of them will decide differently.

## One valve, three states

Two switches have four settings, and we wanted three: shut, filling, or draining. A *variant* lists exactly the cases there are:

<!-- example: missing_case.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let valve = type | Shut | Filling of int{1..50} | Draining of int{1..50}

let next_level (level : litres) (v : valve) : litres =
  match v with
  | Shut -> level
  | Filling rate -> if level + rate <= 1000 then level + rate else 1000
```

A `valve` is one of the three and never two at once. Filling and draining have a rate, in litres a minute. A shut valve has none, so there is no number to set to zero and hope that nobody reads.

`match` looks at which case it has and runs the line for that one. In `Filling rate ->`, `rate` is a name for the number that came with the case. You can't get at a rate without first finding out that there is one.

The program above forgets something:

```console
$ piac --verify missing_case.pia
missing_case.pia:6:3: error: the match does not cover Draining; add an arm for each, or '_'
...
```

This helps most later on. On the day someone adds a fourth case, such as `Flushing`, every `match` that doesn't handle it stops compiling, and the errors are the list of places to visit. The `_` in the message stands for "anything else". It is handy, and it gives that list up, so for a type of your own it is usually better to name the cases.

<!-- example: next_level.pia -->
```ocaml
let litres = int{0..1000}

let valve = type | Shut | Filling of int{1..50} | Draining of int{1..50}

let next_level (level : litres) (v : valve) : litres =
  match v with
  | Shut -> level
  | Filling rate -> if level + rate <= 1000 then level + rate else 1000
  | Draining rate -> if level > rate then level - rate else 0
```

## A rule between two fields

There is one bad state left. The tank can be at 990 litres with the valve filling at 50, and a minute from now it overflows. `next_level` hides that by stopping at 1000, but real water doesn't stop because a number did.

Neither field is wrong by itself. 990 is a fine level and 50 is a fine rate. What's wrong is having them together, so the rule belongs to the record. You write it after `where`:

<!-- example: keeps_filling.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let valve = type | Shut | Filling of int{1..50} | Draining of int{1..50}

let safe (level : litres) (v : valve) : bool =
  match v with
  | Filling rate -> level + rate <= 1000
  | Shut -> true
  | Draining rate -> true

let tank = type { level : litres; valve : valve }
  where safe level valve

let tick (t : tank) : tank =
  match t.valve with
  | Shut -> t
  | Filling rate -> { level = t.level + rate; valve = t.valve }
  | Draining rate ->
    { level = if t.level > rate then t.level - rate else 0; valve = t.valve }
```

`safe` is an ordinary function. It says that a valve may be filling only if the next minute's water still fits. With `where safe level valve`, a `tank` that breaks the rule is not a `tank`, in the way that 1001 is not a `litres`.

`tick` moves the tank on by one minute, and it isn't good enough:

```console
$ piac --verify keeps_filling.pia
...
keeps_filling.pia:12:9: failed: the postcondition holds
  counterexample: t.level = {{[0-9]+}}, t.valve.tag = 1, t.valve.Filling = {{[0-9]+}}, t.valve.Draining = {{[0-9]+}}
3 proved, 1 failed, 0 skipped
```

The line it points at is the `where`. `tick` has no `ensures`, but it returns a `tank`, and that is a promise too.

A variant takes a moment to read in a counterexample. The `tag` says which case it is, counting from 0 in the order you listed them, so 1 is `Filling`. Only that case's number matters here, and the one shown for `Draining` can be ignored.

Now the story makes sense. The water from this minute went in safely, since the tank that `tick` was given obeyed the rule. That is why the `+` proves with no check around it. But the valve was left open, and there is no room for the minute after. So `tick` has to shut it in time:

<!-- example: controller.pia -->
```ocaml
let litres = int{0..1000}

let valve = type | Shut | Filling of int{1..50} | Draining of int{1..50}

let safe (level : litres) (v : valve) : bool =
  match v with
  | Filling rate -> level + rate <= 1000
  | Shut -> true
  | Draining rate -> true

let tank = type { level : litres; valve : valve }
  where safe level valve

let tick (t : tank) : tank =
  match t.valve with
  | Shut -> t
  | Filling rate ->
    let after = t.level + rate in
    if safe after t.valve then { level = after; valve = t.valve }
    else { level = after; valve = Shut }
  | Draining rate ->
    if t.level > rate then { level = t.level - rate; valve = t.valve }
    else { level = 0; valve = Shut }

let turn (t : tank) (wanted : valve) : tank =
  if safe t.level wanted then { level = t.level; valve = wanted }
  else { level = t.level; valve = Shut }
```

Every goal proves. `turn` is how the rest of the program opens a valve, and it has to ask first. Leave its `if` out, and always return `{ level = t.level; valve = wanted }`, and it fails in the same way that `tick` did.

The rule is written once. Whoever takes a `tank` can count on it, and whoever makes one has to prove it. No function needs a line at the top that checks whether the tank it was given makes sense.

## An hour of ticks

There is one place where you have to say the rule again. Here is an hour of the controller's life, added to the program above:

<!-- example: hour.pia -->
```ocaml
let litres = int{0..1000}

let valve = type | Shut | Filling of int{1..50} | Draining of int{1..50}

let safe (level : litres) (v : valve) : bool =
  match v with
  | Filling rate -> level + rate <= 1000
  | Shut -> true
  | Draining rate -> true

let tank = type { level : litres; valve : valve }
  where safe level valve

let tick (t : tank) : tank =
  match t.valve with
  | Shut -> t
  | Filling rate ->
    let after = t.level + rate in
    if safe after t.valve then { level = after; valve = t.valve }
    else { level = after; valve = Shut }
  | Draining rate ->
    if t.level > rate then { level = t.level - rate; valve = t.valve }
    else { level = 0; valve = Shut }

let hour (start : tank) : tank =
  let now : mutable tank = start in
  for i in 0 .. 60
    invariant safe now.level now.valve
  do now <- tick now done;
  now
```

After a loop, Pia knows only what the invariants say about what the loop changed. That goes for a record's `where` as well, so the loop states it. Without that line, Pia can't show that the tank it hands to `tick` is a proper one.

## Words from outside

Someone at a control panel types `fill`, `drain` or `stop`, and it reaches the program as bytes. `[u8]` is a slice of bytes, and a `match` can compare one with text:

<!-- example: parse.pia -->
```ocaml
let valve = type | Shut | Filling of int{1..50} | Draining of int{1..50}

let command = type | Turn of valve | Unknown

let parse (text : [u8]) : command =
  match text with
  | "fill" -> Turn (Filling 10)
  | "drain" -> Turn (Draining 10)
  | "stop" -> Turn Shut
  | _ -> Unknown
```

Here the `_` is needed, because nobody can list every text that a person might type. It would have been easy to return `Shut` for the ones we don't know. Then a typing mistake would close the valve, and the rest of the program could never tell. `Unknown` keeps the mistake visible, and whoever gets a `command` has to decide what to do about it.

This is a good habit at every edge of a program. Turn what comes in from outside into one of your own types as early as you can. From there on, the types do the checking.

## Choosing types

When you design a type, try to write down a value that makes no sense. If you can, the type is too loose, and there are three ways to tighten it:

- One number that goes too far wants a range, as in `int{0..1000}`.
- Several fields that can contradict each other often want to be one variant, as the two switches did.
- Fields that are fine apart and wrong together want a `where`.

Try them in that order. A range and a variant say what one value can be, and Pia carries that through loops for you. A `where` is a rule you may have to repeat, as `hour` did.

## Try it

1. Add a fourth case to `valve` in `controller.pia`, `Flushing of int{1..50}`, for when water comes in and goes straight out again. Don't change anything else at first, and let the errors tell you where to go.
2. Write `obey`, which takes a `tank` and a `command` and returns a `tank`. What should it do with `Unknown`?
3. The tank must never be drained below 100 litres, so that the pump doesn't run dry. Which type should change, and how? Change it, then follow the goals that fail.
