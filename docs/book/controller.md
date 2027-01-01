# Project: the whole controller

We've had a tank that can't overflow since the second chapter, and we've never filled one. In this project all the pieces come together: the sensor, the rules on the wall, what to do when the sensor is silent, and the valve. At the end there's a statement about the whole of it, for every minute of every day.

There's nothing new in here. What's worth watching is where things go.

## Who knows what

Before any code, decide what each part is allowed to know. Here are five modules:

- `Tank.Rules` knows the rules, and how much goes through the valve.
- `Tank.Plant` knows the sensor and the valve, which means that it knows C.
- `Tank.Control` decides what to do in the next minute. It has never heard of C.
- `Tank.Main` runs the loop and prints.
- `Tank.Always` says what is true of all this. Nothing uses it when the program runs.

You can test whether such a list is any good. For each thing that could change, ask how many of them hear about it. A new sensor is for `Plant`. New rules are for `Rules`. If everybody has to know about everything, draw the lines again.

Begin with `coal new tank`.

## The rules

`src/Tank/Rules.pia` starts with what the others may see:

<!-- untested: one module of a package; built and run with coal when it was written -->
```ocaml
module Tank.Rules : Rules

interface Rules = sig
  let litres = int{0..1000}
  let valve = type | Closed | Trickle | Open

  (** What goes through the valve in a minute. *)
  let flow : (v : valve) -> int{0..100}
    ensures result = (match v with Closed -> 0 | Trickle -> 10 | Open -> 100)

  (** How to set the valve, from the sheet on the wall. *)
  let decide : (level : litres) -> valve
    ensures level + flow result <= 1000
    ensures level < 200 ==> result = Open
end

let flow (v : valve) : int{0..100}
= match v with Closed -> 0 | Trickle -> 10 | Open -> 100

```

Then comes the [language for rules](rules.md), copied from the chapter about it: `below`, `rising`, `controller`, `read_line` and `controller_from`. And at the end of the file is the sheet:

<!-- untested: one module of a package; built and run with coal when it was written -->
```ocaml
controller_from "decide" R"(
900 open
990 trickle
)"
```

The interface lists `decide`, which nobody wrote. `controller_from` writes it. That makes no difference to the other modules: they see its contract, and that's all they ever see of any function.

## The plant

To try things out on a desk you need a tank that isn't there. So here's a pretend one, in `c/plant.c`:

```c
#include <stdint.h>

static int32_t level = 860;
static int32_t flow = 0;
static int32_t ticks = 0;

/* The level in litres, or -1 if the sensor doesn't answer. */
int32_t plant_level(void) { return ticks == 3 || ticks == 4 ? -1 : level; }

/* Sets the valve to so many litres a minute. */
void plant_valve(uint8_t litres) { flow = litres; }

/* A minute goes by, and the town uses some water. */
void plant_wait(void) {
  ticks++;
  level += flow;
  level -= ticks < 6 ? 15 : 70;
}
```

The town uses a little water at first and a lot after the sixth minute. And in the fourth and the fifth minute somebody trips over the sensor's cable.

`src/Tank/Plant.pia` is the only module that knows about it:

<!-- untested: one module of a package; built and run with coal when it was written -->
```ocaml
module Tank.Plant : Plant

import Tank.Rules.Rules { litres, valve, flow }

interface Plant = sig
  (** Why there is no level. *)
  let trouble = type | NoAnswer | OutOfRange of i32

  let read_level : () -> result litres trouble

  (** Sets the valve. *)
  let set : (v : valve) -> unit

  (** Waits for a minute. *)
  let wait : () -> unit
end

let plant_level () : i32
  ensures true
= extern "plant_level"

let plant_valve (amount : u8) : unit
  ensures true
= extern "plant_valve"

let plant_wait () : unit
  ensures true
= extern "plant_wait"

let read_level () : result litres trouble
= let raw = plant_level () in
  if raw = -1 then Err NoAnswer
  else if raw < 0 || raw > 1000 then Err (OutOfRange raw)
  else Ok raw

let set (v : valve) : unit = plant_valve (flow v)

let wait () : unit = plant_wait ()
```

It follows the habit from [Calling C](foreign.md): promise nothing for the C functions, and check what comes back in one place. When the real driver arrives, this is the file that changes, and `coal.toml` with it, where the C code is named with a reason:

```toml
[[c]]
source = "c/plant.c"
reason = "a pretend tank, to try the controller on a desk"
```

## One minute

What should the controller do when the sensor doesn't answer? That's not a question for a programmer. We asked, and the answer was: close the valve. A dry tap for a few minutes is a nuisance, and water in the cellar of the school is worse.

`src/Tank/Control.pia` plans a single minute:

<!-- untested: one module of a package; built and run with coal when it was written -->
```ocaml
module Tank.Control : Control

import Tank.Rules.Rules { litres, valve, flow, decide }
import Tank.Plant.Plant { trouble }

interface Control = sig
  (** The setting for this minute, and for how many minutes the sensor has been silent. *)
  let plan = type { valve : valve; silent : int{0..3} }

  (** Plans a minute, from what the sensor said and the minutes of silence before it. *)
  let next : (seen : result litres trouble) -> (silent : int{0..3}) -> plan
    ensures (match seen with
             | Ok level -> level + flow result.valve <= 1000 && result.silent = 0
             | Err _ -> result.valve = Closed && result.silent > 0)
end

let next (seen : result litres trouble) (silent : int{0..3}) : plan
= match seen with
  | Ok level -> { valve = decide level; silent = 0 }
  | Err _ -> { valve = Closed; silent = if silent < 3 then silent + 1 else 3 }
```

It's tiny, and the only thing it does is decide. It doesn't read the sensor and it doesn't touch the valve. It gets what the sensor said and gives back a plan. That's why its contract can say everything: if there's a level, the valve is set so that the water fits, and if there isn't, it's closed.

Try to keep such a module in everything that you write. The part that decides should be small, and it should do nothing else. Then it can be proved, and the part that touches the world can be so simple that there's little to get wrong.

## The loop

`src/Tank/Main.pia` does the same thing each minute: read, plan, set, wait.

<!-- untested: one module of a package; built and run with coal when it was written -->
```ocaml
module Tank.Main

import Tank.Rules.Rules { litres, valve }
import Tank.Plant.Plant { trouble, read_level, set, wait }
import Tank.Control.Control { plan, next }
import Pia.Io.Console.Console { print }
import Pia.Sys.Fs.Fs { errno }

let rec print_number (n : u32) : result unit errno
  decreases n
= (if n >= 10 then print_number (n / 10) else Ok ())?;
  let digit = n % 10 in
  print "0123456789".[digit .. digit + 1]

let print_level (seen : result litres trouble) : result unit errno
= match seen with
  | Ok level -> (print_number level?; print " litres, ")
  | Err _ -> print "no answer, "

let print_valve (v : valve) : result unit errno
= match v with
  | Closed -> print "closed\n"
  | Trickle -> print "trickle\n"
  | Open -> print "open\n"

(** Runs the tank for so many minutes. *)
let rec run (minutes : u32) (silent : int{0..3}) : result unit errno
  decreases minutes
= if minutes = 0 then Ok ()
  else (
    let seen = read_level () in
    let p = next seen silent in
    set p.valve;
    print_level seen?;
    print_valve p.valve?;
    wait ();
    run (minutes - 1) p.silent)

let main () = run 12 0
```

The real one runs for ever, and this one runs for twelve minutes, so that we can look at it:

```text
$ coal run
coal: not proved, trusted as C code: c/plant.c: a pretend tank, to try the controller on a desk
coal: built 7 modules, 4 compiled; 34 new goals, 31 solved; every goal has a signed proof
860 litres, open
945 litres, trickle
940 litres, trickle
no answer, closed
no answer, closed
905 litres, trickle
845 litres, open
875 litres, open
905 litres, trickle
845 litres, open
875 litres, open
905 litres, trickle
```

Follow it for a while. The valve opens at 860, and a minute later there are 945 litres, so it goes down to a trickle. The cable comes out, the valve closes, and when the sensor is back the tank is a bit lower and all is well.

## Always

Twelve minutes went well. We want to know about all of them.

Each module has kept its own promise. But nobody has said yet what they add up to, and that's a mistake which is easy to make: five proved parts, and a gap between two of them. So write down the whole story once. What is there in the tank a minute from now?

<!-- untested: one module of a package; built and run with coal when it was written -->
```ocaml
module Tank.Always

import Tank.Rules.Rules { litres, valve, flow }
import Tank.Plant.Plant { trouble }
import Tank.Control.Control { plan, next }

(** What happens in a minute: does the sensor answer, and how much would the town like? *)
let minute = type { answers : bool; wanted : litres }

(** The water in the tank, and what the controller remembers. *)
let state = type { level : litres; silent : int{0..3} }

(** The state a minute later. The town can't take more than there is. *)
let spec later (s : state) (m : minute) : state
= let p = next (if m.answers then Ok s.level else Err NoAnswer) s.silent in
  let full : int{0..1100} = s.level + flow p.valve in
  { level = if full <= m.wanted then 0 else full - m.wanted; silent = p.silent }

(** The state after the first n minutes of a day. *)
let rec spec after (start : state) (day : [minute]) (n : usize) : state
  requires n <= len day
  decreases n
= if n = 0 then start else later (after start day (n - 1)) day.[n - 1]
```

Where is the statement? Look for an `ensures`, and there's none. It's in the types. `later` gives a `state`, and the `level` of a `state` is `litres`, from 0 to 1000. `full` may be as much as 1100. To put it into a `state`, Pia has to prove that what's left fits, for every level, for every amount that the town might want, and whether the sensor answers or not. That's the line to look at:

```text
src/Tank/Always.pia:17:13: proved: the value fits in int{0..1000} [presburger]
```

And `after` says it about a whole day. It takes any list of minutes, as long as you like, and gives a `state` again. So there's no minute in any day after which the tank holds more than 1000 litres. The second chapter said this about one pour. Now it's said about the whole system, and it's one word in a type.

## Does it hold together?

Let's break it, and see who notices.

Write `950 open` on the sheet:

```text
$ coal run
...
src/Tank/Rules.pia:89:1: unproved: the postcondition holds in 'decide'
...
```

Now let the valve trickle when the sensor is silent, by changing `Closed` in the last line of `Control.pia`:

```text
src/Tank/Control.pia:12:5: unproved: the postcondition holds in 'next'
```

That was to be expected, because its contract says `Closed`. But say that somebody has a reason, and changes the contract as well, so that it only promises to count the silent minutes. Now `Control` is content. Its proof goes through, and a reviewer who's in a hurry sees green. It's `Always` that isn't:

```text
$ coal check
...
src/Tank/Always.pia:17:13: unproved: the value fits in int{0..1000} in 'later'
```

Ask `piac` for the details, and it tells you how it would happen:

```text
src/Tank/Always.pia:17:13: failed: the value fits in int{0..1000}
  counterexample: s.level = 989, s.silent = 0, m.answers = false, m.wanted = 1, value = 1088
```

A tank at 989 litres, the sensor silent, and a valve that is no longer promised to be closed.

That's what the fifth module is for. It makes the program no better today. It holds the others together when they change, and they will.

## What did we prove?

We asked this at the end of [the last project](daylog.md), so we should ask it again.

It's proved that in the tank of `later` the water never goes over 1000 litres. Whether the tank on the hill is like the one in `later` is for you to say. We said that no more than 100 litres come through an open valve in a minute. We said that nothing leaks, that it doesn't rain into it, and that the controller looks once a minute and not once in two. And when the sensor gives a number between 0 and 1000, we believe it.

None of that can be proved by a compiler. But it's all in one place now, a dozen lines long, and you can show it to somebody who knows the tank. They don't have to read the program. They have to read `later`, and say: yes, that's how it is.

## Try it

1. When the sensor has been silent for three minutes, ring a bell. Which modules change? Write in a contract when it has to ring.
2. The valve is old and lets 10 litres through even when it's closed. Put that in `flow`. Which two modules complain, and can new rules on the sheet help?
3. Somebody wants to save power and look only every second minute. Which line do you change first? Find rules that work.
4. Prove in `Always` that the tank recovers: when it holds less than 200 litres, the sensor answers and the town wants no more than 100, then there's no less in it a minute later. It won't prove at first. Which promise got lost on its way from `Rules` to `Always`?
