# Proofs that write themselves

The metaprograms so far have written code for us. They can also write the other half of a Pia program: the theories that say what things are, and the steps of a proof. You may wonder whether that is wise. We'll see what happens when such a program gets it wrong.

## A table of states

The pump that fills our tank has rules. It must be primed before it's switched on, which means that there has to be water in it. And when it's switched off, that water runs back down the pipe, so next time it has to be primed again. A pump that runs dry burns out in minutes.

The maker's manual has this as a table. We could write [a theory](theory.md) for it, with a function for each thing you can do to a pump, a rule for where each of them leads, and a model to show that the rules make sense. All of it would follow from the table, line by line, and that's just the work to give to a metaprogram. There's one in Pia already, and it's called `machine`:

<!-- example: morning.pia -->
<!-- expect: fail -->
```ocaml
let pump_state = type | Stopped | Primed | Running

let theory Pump = machine "pump" pump_state Stopped
  [ edge Stopped "prime" Primed
  ; edge Primed "switch_on" Running
  ; edge Running "switch_off" Stopped ]

(** A morning at the pump house. *)
let lemma morning (p : Pump.pump) : unit
  requires Pump.at p = Stopped
  ensures Pump.at (Pump.switch_off (Pump.switch_on (Pump.prime p))) = Stopped
= ()

(** After a break, switch it on again. *)
let lemma after_the_break (p : Pump.pump) : unit
  requires Pump.at p = Running
  ensures Pump.allowed_switch_on (Pump.switch_off p)
= ()
```

Each `edge` is a line of the table: a pump that is `Stopped` can be primed, and then it is `Primed`. From these three lines and the state that a new pump starts in, `machine` writes the theory `Pump`. Here's what you get:

- `Pump.pump`, which is any pump at all. We never learn what one is made of.
- `Pump.start`, a new pump, and `Pump.at p`, the state that `p` is in.
- `Pump.prime p`, `Pump.switch_on p` and `Pump.switch_off p`, the pump after you have done that to it.
- `Pump.allowed_prime p` and so on, which say whether the table lets you.

The first lemma goes round the table once, and Pia follows. The second is what somebody on the night shift believed:

```console
$ piac --verify morning.pia
...
morning.pia:17:3: failed: the postcondition holds
  counterexample in the model 'pump_states': p.tag = 2
...
12 proved, 1 failed, 0 skipped
```

State 2 is `Running`, counted from 0. Switch off a running pump and it's stopped, not primed, and a stopped pump can't be switched on.

## Who checks the table

We wrote two lemmas, and Pia looked at thirteen goals. The other eleven are about what `machine` wrote. Here is one of the lines left out above:

```console
$ piac --verify morning.pia
...
morning.pia:3:1: proved: the model 'pump_states' meets the axiom 'machine<"pump", pump_state, Stopped, #e8faf983>.switch_off_from_Running' [presburger]
...
```

`machine` wrote a theory, and it wrote a model of it too, a simple pump which is nothing but its state. Pia proves that the model keeps every rule, in the same way as it would have done for a theory of ours. So you don't have to trust `machine`. If it had a mistake in it, and wrote two rules that can't both be true, no model could keep them, and the build would stop at the line with the table.

What nobody can check for you is the table itself. If the manual is wrong, or you copied it wrong, then you have a fine theory of some other pump. At least it's short enough to be read aloud to the person who services it.

## The table at work

In the program there's a real pump on a port. We give it a `spec` field that says where it is in the table. That field is for the proofs only, and it isn't there when the program runs:

<!-- example: two_hours.pia -->
<!-- expect: fail -->
```ocaml
let pump_state = type | Stopped | Primed | Running

let theory Pump = machine "pump" pump_state Stopped
  [ edge Stopped "prime" Primed
  ; edge Primed "switch_on" Running
  ; edge Running "switch_off" Stopped ]

(** The pump in the program, and where it is in the table. *)
let pump_house = type { port : u8; spec is : Pump.pump }

let write_port (port : u8) (value : u8) : unit
  ensures true
= extern "port_write"

(** Let water into the pump, so that it doesn't run dry. *)
let prime (h : inout mutable pump_house) : unit
  requires Pump.allowed_prime h.is
  ensures h.is = Pump.prime (old h.is)
= write_port h.port 1;
  h.is <- Pump.prime h.is

let switch_on (h : inout mutable pump_house) : unit
  requires Pump.allowed_switch_on h.is
  ensures h.is = Pump.switch_on (old h.is)
= write_port h.port 2;
  h.is <- Pump.switch_on h.is

let switch_off (h : inout mutable pump_house) : unit
  requires Pump.allowed_switch_off h.is
  ensures h.is = Pump.switch_off (old h.is)
= write_port h.port 0;
  h.is <- Pump.switch_off h.is

(** Two hours of pumping with a break in the middle. *)
let two_hours (h : inout mutable pump_house) : unit
  requires Pump.at h.is = Stopped
  ensures Pump.at h.is = Stopped
= prime h;
  switch_on h;
  switch_off h;
  switch_on h;
  switch_off h
```

Each function asks that the table allows what it does, and moves the pump along. The day plan doesn't:

```console
$ piac --verify two_hours.pia
...
two_hours.pia:41:3: failed: the precondition of 'switch_on' holds
...
19 proved, 1 failed, 0 skipped
```

After the break, the pump would have run dry. Put `prime h;` before the second `switch_on h`, and everything proves.

We had [states that cannot exist](states.md) before, with a variant that holds only what belongs to each state. Use that when the program itself has to remember where it is and decide what to do. The table is for a rule about the *order* of calls. It costs nothing when the program runs, and it's one page that the whole program is held to.

## The same proof again

In [Saying what you mean](lemmas.md) we proved facts about any number of loads, with lemmas that call themselves for one load fewer. Here are two more. The first says that an empty load brings no water. The second is about a cheap meter which misses the first litre of every load, and says that it's never off by more than the number of loads:

<!-- example: meter.pia -->
```ocaml
let litres = int{0..1000}

(** What came in the first n loads. *)
let spec delivered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else delivered loads (n - 1) + loads.[n - 1]

(** How many of the first n loads were empty. *)
let spec empties (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= n
  decreases n
= if n = 0 then 0 else empties loads (n - 1) + (if loads.[n - 1] = 0 then 1 else 0)

(** What a meter shows that misses the first litre of every load. *)
let spec metered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else metered loads (n - 1) + (if loads.[n - 1] = 0 then 0 else loads.[n - 1] - 1)

let lemma empties_bring_nothing (loads : [litres]) (n : usize) : unit
  requires n <= len loads
  ensures delivered loads n <= 1000 * (n - empties loads n)
  decreases n
= if n > 0 then empties_bring_nothing loads (n - 1)

let lemma meter_misses_little (loads : [litres]) (n : usize) : unit
  requires n <= len loads
  ensures metered loads n <= delivered loads n
  ensures delivered loads n <= metered loads n + n
  decreases n
= if n > 0 then meter_misses_little loads (n - 1)
```

Look at the two bodies. They are the same sentence: *if there's a load left, prove this for one fewer first*. The next lemma about loads will say it too. You can write that down once, as a program:

<!-- example: meter_by.pia -->
```ocaml
let litres = int{0..1000}

(** What came in the first n loads. *)
let spec delivered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else delivered loads (n - 1) + loads.[n - 1]

(** How many of the first n loads were empty. *)
let spec empties (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= n
  decreases n
= if n = 0 then 0 else empties loads (n - 1) + (if loads.[n - 1] = 0 then 1 else 0)

(** What a meter shows that misses the first litre of every load. *)
let spec metered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else metered loads (n - 1) + (if loads.[n - 1] = 0 then 0 else loads.[n - 1] - 1)

(** Prove it for one fewer first. *)
let meta one_fewer (goal : syntax) (n : syntax) : list =
  let args = map (let (p) => if p = name n then `( $n - 1 ) else p) (params goal) in
  [ `( if $n > 0 then $(make_call (name goal) args) ) ]

let lemma empties_bring_nothing (loads : [litres]) (n : usize) : unit @by(one_fewer n)
  requires n <= len loads
  ensures delivered loads n <= 1000 * (n - empties loads n)
  decreases n
= ()

let lemma meter_misses_little (loads : [litres]) (n : usize) : unit @by(one_fewer n)
  requires n <= len loads
  ensures metered loads n <= delivered loads n
  ensures delivered loads n <= metered loads n + n
  decreases n
= ()
```

A metaprogram that writes steps of a proof is called a *tactic*. `@by(one_fewer n)` runs ours on the lemma that it stands on. It gets the lemma as its first argument, and then whatever you gave it, here `n`. It may ask the lemma for its `name`, for its `params`, and for what it assumes and says, with `hypotheses` and `conclusion`. What it returns is a list of steps, which go in before the body.

This one takes the lemma's parameters, puts `n - 1` where `n` was, and makes a call to the lemma itself. For `empties_bring_nothing` that gives

<!-- untested: what the tactic writes, not a program -->
```ocaml
if n > 0 then empties_bring_nothing loads (n - 1)
```

which is the line we wrote by hand.

## A tactic that is wrong

Leave out the `- 1` in the tactic, so that it says `` `( $n ) ``. Now each lemma is proved by calling itself about the very same thing. That's no proof at all, and if it were accepted, you could prove anything with it.

<!-- example: circle.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

(** What came in the first n loads. *)
let spec delivered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else delivered loads (n - 1) + loads.[n - 1]

(** How many of the first n loads were empty. *)
let spec empties (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= n
  decreases n
= if n = 0 then 0 else empties loads (n - 1) + (if loads.[n - 1] = 0 then 1 else 0)

(** What a meter shows that misses the first litre of every load. *)
let spec metered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else metered loads (n - 1) + (if loads.[n - 1] = 0 then 0 else loads.[n - 1] - 1)

(** Prove it for one fewer first. *)
let meta one_fewer (goal : syntax) (n : syntax) : list =
  let args = map (let (p) => if p = name n then `( $n ) else p) (params goal) in
  [ `( if $n > 0 then $(make_call (name goal) args) ) ]

let lemma empties_bring_nothing (loads : [litres]) (n : usize) : unit @by(one_fewer n)
  requires n <= len loads
  ensures delivered loads n <= 1000 * (n - empties loads n)
  decreases n
= ()

let lemma meter_misses_little (loads : [litres]) (n : usize) : unit @by(one_fewer n)
  requires n <= len loads
  ensures metered loads n <= delivered loads n
  ensures delivered loads n <= metered loads n + n
  decreases n
= ()
```

```console
$ piac --verify circle.pia
...
circle.pia:29:71: failed: the measure of 'empties_bring_nothing' decreases
...
circle.pia:35:69: failed: the measure of 'meter_misses_little' decreases
...
31 proved, 2 failed, 0 skipped
```

Pia doesn't take a tactic's word for anything. What it writes is checked like the steps that you write, so the worst that a bad one can do is to fail. And a good one can't help a lemma that's false. Claim that the meter is never off at all, and `one_fewer` writes the same step as before, and the lemma fails.

That's why it's safe to be clever here. Write tactics, copy them from others, let a machine write them for you. You only have to read what the lemma says.

## Does the real pump keep to the table?

One thing is still taken on trust. The pump's driver is in C. Our functions say that the pump moves along the table, because we wrote that they do. [We know what to do](foreign.md#test-what-you-cant-prove) with C that we can't prove: we try it.

But `G.check` calls one function at a time, and a driver like this seldom goes wrong in a single call. It goes wrong when you do *this*, and then *that*, and then the first thing again. So we need something that goes for a walk:

<!-- example: driver.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
@trusted
import Pia.Core.Order.Ops
import Pia.Core.Option.Optional
import Pia.Test.Arb.Arb
import Pia.Test.Gen.Gen as G

let pump_state = type | Stopped | Primed | Running

let theory Pump = machine "pump" pump_state Stopped
  [ edge Stopped "prime" Primed
  ; edge Primed "switch_on" Running
  ; edge Running "switch_off" Stopped ]

let pump_reset () : u8 = extern "pump_reset"
let pump_prime (pump : u8) : unit = extern "pump_prime"
let pump_on (pump : u8) : unit = extern "pump_on"
let pump_off (pump : u8) : unit = extern "pump_off"
let pump_ready (pump : u8) : bool = extern "pump_ready"

(** The maker's pump, and where it is in the table. *)
let pump_house = type { id : u8; spec is : Pump.pump }

let reset () : pump_house
  ensures result.is = Pump.start
= { id = unsafe pump_reset; is = Pump.start }

let prime (h : inout mutable pump_house) : unit
  requires Pump.allowed_prime h.is
  ensures h.is = Pump.prime (old h.is)
= unsafe pump_prime h.id;
  h.is <- Pump.prime h.is

let switch_on (h : inout mutable pump_house) : unit
  requires Pump.allowed_switch_on h.is
  ensures h.is = Pump.switch_on (old h.is)
= unsafe pump_on h.id;
  h.is <- Pump.switch_on h.is

let switch_off (h : inout mutable pump_house) : unit
  requires Pump.allowed_switch_off h.is
  ensures h.is = Pump.switch_off (old h.is)
= unsafe pump_off h.id;
  h.is <- Pump.switch_off h.is

(** Is there water in the pump, so that it can be switched on? *)
let ready (h : pump_house) : bool
  ensures result = Pump.allowed_switch_on h.is
= let r = unsafe pump_ready h.id in
  assume r = Pump.allowed_switch_on h.is;
  r

@test G.walk Pump
  [ G.operation "start" reset
  ; G.operation "prime" prime
  ; G.operation "switch_on" switch_on
  ; G.operation "switch_off" switch_off
  ; G.operation "allowed_switch_on" ready ] ()
```

`G.walk` takes the theory and a list that says which function does what. It calls them in all sorts of orders, though never one that its `requires` forbids. Beside the real pump it keeps the simple one, the model that `machine` wrote. Whenever a function returns something, such as `ready`, it asks the model as well, and the two must agree.

This is the C that came with the pump:

```c
#include <stdint.h>

/* 0: stopped, 1: primed, 2: running. */
static uint8_t state;

uint8_t pump_reset(void) { state = 0; return 1; }
void pump_prime(uint8_t pump) { state = 1; }
void pump_on(uint8_t pump) { state = 2; }
void pump_off(uint8_t pump) { state = state == 2 ? 1 : 0; }
uint8_t pump_ready(uint8_t pump) { return state == 1; }
```

I made a package with the module `Pump.Driver`, named the C file in `coal.toml`, and ran it:

```text
$ coal test
...
coal: testing Pump.Driver
90 proved, 0 failed, 0 skipped
src/Pump/Driver.pia:54:7: failed: the walk 'Pump_walk' does not hold at steps = [Pump_prime; Pump_switch_on; Pump_switch_off; Pump_allowed_switch_on], result = Pump_walk_broke_at 4 [run 23; 0 rows discarded, seed 1347876028710368573, 7 rows made from the solver's; made smaller in 100 replays]
  call: Pump_walk [Pump_prime; Pump_switch_on; Pump_switch_off; Pump_allowed_switch_on]
3 run cases: 2 passed, 1 failed, 0 not decided
coal: tested 1 module, 1 failed
```

Read the steps. Prime it, switch it on, switch it off, and ask whether it's ready. The driver says yes. Whoever wrote it thought, like the night shift, that a pump which has been running still has its water. No single call is wrong. It takes four, in that order, and the walk found them and threw away every step that didn't matter.

With `state = 0` in `pump_off`, all three pass. Two of the three are walks that `machine`'s table asks for by itself: they make sure that every line of it is tried, and every pair of lines that can follow each other, however the dice fall.

It's still a test and not a proof. If you want the trust report to say which functions have been walked and with which C file, [the verifier's page](../verifier.md#spec-functions-and-lemmas) shows how.

## Which one to use

- If there's a rule about the order of calls, write the table with `machine`, and give the thing it's about a `spec` field.
- If the program has to remember the state and act on it, use a variant.
- Write a proof by hand first. When you have written the same one three times, make it a tactic.
- Don't worry about whether a tactic is right. Worry about what the lemma says.
- If C code stands behind a theory, walk it. Put in every function that returns something, because those are where a mistake can be seen.

## Try it

1. The new pump has a valve that keeps the water in. Switching it off leaves it `Primed`, and a new event, `"drain"`, takes it from `Primed` to `Stopped`. Change the table in `two_hours.pia`. Which line fails now, and what has to be added?
2. Add an event `"trip"` for when the fuse blows, which can happen when the pump is primed and when it's running. Prove that a pump that has tripped can always be primed.
3. Write `fulls`, which counts the loads that aren't empty, and prove by `one_fewer` that the empty ones and the full ones make up `n`.
4. Take `ready` out of the list in `driver.pia`, and run it with the C that came with the pump. Why does the walk find nothing now?
