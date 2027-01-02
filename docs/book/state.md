# State that lasts

Up to now every function in this book was given the level and returned a new one. Somebody has to hold on to it in between, and so far that was `main`. In a real controller the pump's code, the tap's code and the alarm all want the same level, and passing it through each of them gets tiresome. So the module that looks after the tank can keep the level itself.

## A value that the module keeps

Write a `let` outside every function, and make it `mutable`:

<!-- example: kept.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let poured : mutable u64 = 0
let drawn : mutable u64 = 0

let level : mutable litres
  invariant drawn <= poured && level = poured - drawn
= 0

let fill (inflow : int{1..50}) : bool
= if level + inflow <= 1000 && poured < 1'000'000'000 then
    (level <- level + inflow;
     poured <- poured + inflow;
     true)
  else false

let draw (outflow : int{1..50}) : bool
= if outflow <= level then
    (level <- level - outflow;
     drawn <- drawn + outflow;
     true)
  else false

let drain () : unit = level <- 0
```

This is called *module state*. There is one `level`, it starts at 0, and it lives as long as the program does. The module also keeps two meters, like the ones on the pipes: all the water that ever came in, and all that ever went out.

People are wary of state like this, and they have good reasons. Any function may change it, so to know what it holds you have to read them all, and read them again after every change. What you want is a sentence that is true of the state whoever touched it last. That is an invariant, and here it says that the level is what came in less what went out. You have met the word twice already. A loop's invariant holds at every turn of the loop, and a record's holds for every value of the type. This one holds whenever no function of the module is running.

```console
$ piac --verify kept.pia
...
kept.pia:7:29: proved: 'fill' keeps the invariant of 'level' [smt]
...
kept.pia:7:29: proved: 'draw' keeps the invariant of 'level' [smt]
...
kept.pia:7:29: failed: 'drain' keeps the invariant of 'level'
...
```

Look inside `fill`. After its first line the level has gone up and the meter hasn't, so for a moment the invariant is false. That is allowed. A function may break it on the way, and has to mend it before it returns.

`drain` doesn't. Somebody added it for the yearly cleaning, and it empties the tank without telling the meter. Nothing goes wrong on that day. Some weeks later a person compares the meters with the tank, finds 400 litres missing, and goes looking for a leak. The repair is to say where the water went:

<!-- example: drain.pia -->
```ocaml
let litres = int{0..1000}

let poured : mutable u64 = 0
let drawn : mutable u64 = 0

let level : mutable litres
  invariant drawn <= poured && level = poured - drawn
= 0

let drain () : unit =
  drawn <- drawn + level;
  level <- 0
```

Notice what you didn't have to write. `drain` has no contract, and neither has `fill`. The invariant belongs to the state, so Pia asks it of every function that uses the state, also of the one that somebody adds next year.

## Letting others talk about it

Other modules can't see the state. That is a good start, since nobody else can write it. But it also means that they can't say anything about it. The pump's module wants to promise that after `top_up` there are at least 50 litres in the tank, and it has no word for "in the tank".

The interface can give it one:

<!-- example: tank.pia -->
```ocaml
module Town.Tank : Tank

interface Tank = sig
  let litres = int{0..1000}

  (** What is in the tank. *)
  let level : fixed litres

  let fill : (inflow : int{1..50}) -> unit @changes(level)
    requires level + inflow <= 1000
    ensures level = old level + inflow

  let now : () -> litres
    ensures result = level
end

let level : mutable litres = 0

let fill (inflow : int{1..50}) : unit = level <- level + inflow

let now () : litres = level
```

`fixed` says that others may speak of `level` and never write it. `@changes(level)` says that `fill` may change it. `now` has no such mark, and that is a promise too: asking for the level leaves it alone.

Here is the pump:

<!-- example: pump.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Town.Tank.Tank { litres, level, fill, now }

let top_up () : unit
  ensures level >= 50
= while now () < 50
    decreases 50 - level
  do fill 10 done

let main () : i32 = (top_up (); if now () >= 50 then 0 else 1)
```

```console
$ piac --emit=interface -o . tank.pia
```

```console
$ piac --verify --iface-path=. pump.pia
pump.pia:7:6: proved: the precondition of 'Town.Tank.fill' holds [smt]
pump.pia:6:5: proved: the measure decreases [smt]
pump.pia:4:3: proved: the postcondition holds [presburger]
3 proved, 0 failed, 0 skipped
```

Contracts may name `level`, and the code can't. The code asks `now ()`, and the contract of `now` connects the answer with the state. From that, Pia knows that there is room for 10 litres inside the loop, that the loop ends, and what is true after it.

Now a pump that is in a hurry:

<!-- example: hurry.pia -->
<!-- flags: --iface-path=. -->
<!-- expect: fail -->
```ocaml
import Town.Tank.Tank { litres, level, fill, now }

let twice () : unit
  requires level <= 950
= fill 50; fill 50
```

```console
$ piac --verify --iface-path=. hurry.pia
hurry.pia:5:3: proved: the precondition of 'Town.Tank.fill' holds [presburger]
hurry.pia:5:12: failed: the precondition of 'Town.Tank.fill' holds
1 proved, 1 failed, 0 skipped
```

The first `fill` is fine. The second isn't, because the first one changed the level, and the contract of `fill` says by how much. No number was passed from one call to the other, and Pia still followed the water.

And if the pump tries to set the level itself, with `level <- 0`, it is told whose level it is:

```text
error: 'Town.Tank.level' is state of the module Town.Tank, whose interface lists it as 'fixed': only its own functions change it, so call one of them
```

The module that keeps the state is held to its word as well. Take `@changes(level)` away from `fill`, and the module no longer compiles:

```text
error: this changes 'level', which an interface lists, and 'fill' does not say so: add 'level' to the '@changes' of its interface entry
```

## When to keep state, and when to pass it

State fits when there is one of something in the world: this tank, this screen, this meter. The program has one value because there is one thing.

If there may be two, pass a value instead. A town with three tanks wants a `tank` type and functions that take one, as you have been writing all along. Functions like that are also easier to test, since an example is only its arguments and its answer.

Between the two, keep the part with state small. `fill` and `now` are a few lines each, and the thinking, such as how much to let in, can stay in functions that are given a level and return a number.

## Try it

1. Add `lost` to the first program, a third meter for what evaporates, and a function `evaporate`. What does the invariant say now?
2. Add `draw` to the interface of `Town.Tank`. What should its `requires` say, and can the pump promise that `top_up` and then `draw 50` always works?
3. Give the interface a function `reset` that empties the tank, and leave out its `ensures`. What can the pump still prove after it has called `reset`?
