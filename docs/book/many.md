# More than one tank

Since [the chapter on theories](theory.md) we've had a good way to talk about a tank. There are ten of them in the town, though, and there's more than one thread at work on each. In this chapter we see what changes when there are many tanks, and then what changes when there are many hands.

## Which one did you mean?

A program doesn't hold a tank. It holds something like a handle: a number that says where the tank is connected. Two handles look very much alike, and here somebody has mixed them up:

<!-- example: morning.pia -->
<!-- expect: fail -->
```ocaml
let theory Tank = sig
  (** A tank, whatever it is made of. *)
  let sort tank

  let spec empty : tank
  (** How much is in it, in litres. *)
  let spec level : (t : tank) -> int

  let spec fill : (t : tank) -> (n : int) -> tank
    requires 0 <= n && level t + n <= 1000
  let spec draw : (t : tank) -> (n : int) -> tank
    requires 0 <= n && n <= level t

  let axiom limits (t : tank) ensures 0 <= level t && level t <= 1000
  let axiom empty_level ensures level empty = 0
  let axiom fill_level (t : tank) (n : int)
    requires 0 <= n && level t + n <= 1000
    ensures level (fill t n) = level t + n
  let axiom draw_level (t : tank) (n : int)
    requires 0 <= n && n <= level t
    ensures level (draw t n) = level t - n
end

(** One way to be a tank: a number of litres. *)
let amount = type { litres : int where 0 <= litres && litres <= 1000 }

let model number : Tank = struct
  let sort tank = amount
  let spec empty : amount = { litres = 0 }
  let spec level (t : amount) : int = t.litres
  let spec fill (t : amount) (n : int) : amount =
    if 0 <= n && t.litres + n <= 1000 then { litres = t.litres + n } else t
  let spec draw (t : amount) (n : int) : amount =
    if 0 <= n && n <= t.litres then { litres = t.litres - n } else t
end

(** What is in the tank of each name. *)
let water (id : int) : mutable Tank.tank = Tank.empty

(** The first name that nobody has had. *)
let next : mutable int
  invariant forall (k : int). k >= next ==> unused k
= 0

(** The far end of a cable: where its tank is connected, and which one it is. *)
let valve = type { port : u8; spec id : int }

let connect (port : u8) : valve @changes(water result.id, next)
  ensures old (unused result.id) && unused result.id = false
  ensures Tank.level (water result.id) = 0
= water next <- Tank.empty;
  next <- next + 1;
  { port = port; id = next - 1 }

let pour (v : borrowed valve) (n : int{0..1000}) : unit @changes(water v.id)
  requires unused v.id = false && Tank.level (water v.id) + n <= 1000
  ensures water v.id = Tank.fill (old (water v.id)) n
= water v.id <- Tank.fill (water v.id) n

let take_out (v : borrowed valve) (n : int{0..1000}) : unit @changes(water v.id)
  requires unused v.id = false && n <= Tank.level (water v.id)
  ensures water v.id = Tank.draw (old (water v.id)) n
= water v.id <- Tank.draw (water v.id) n

(** Move 200 litres' worth from the hill to the town. *)
let morning () : unit
= let hill = connect 1 in
  let town = connect 2 in
  pour hill 600;
  take_out town 200;
  pour town 200
```

Every morning the tank on the hill gets 600 litres and passes 200 on to the town. Read `morning` and find the mistake. Then see what Pia says:

```console
$ piac --verify --no-lint morning.pia
...
morning.pia:70:3: failed: the precondition of 'take_out' holds [the solver gave up: smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)]
...
```

Line 70 takes 200 litres out of the tank in the town, and there's nothing in it yet. It should have been `hill`, and with that changed the file proves.

How does Pia know what's in which tank? From this line:

```text
let water (id : int) : mutable Tank.tank = Tank.empty
```

You have seen a module keep [a value of its own](state.md). This is the same, except that there's one for each name. `water 1` is the tank of the name 1, `water 2` that of the name 2, and so on without end. A tank from the theory has no bytes, so none of it is in the program that runs. Names are only there so that contracts can talk about them. The handle carries its name in a `spec` field, `id`.

The mark `@changes(water v.id)` is what keeps the tanks apart. It promises that a call changes the tank of that name and leaves every other as it was. That's why `pour hill 600` tells you nothing new about the town.

And `connect` hands out names. `unused k` is true until somebody puts a tank under the name `k`. The module remembers the first name that nobody has had, so the new tank can't be one that's already in use.

## Two names for one tank

Let's give moving water a function of its own. It takes from one tank and pours into another, and the other ends up with `n` litres more. Could anything be plainer?

<!-- example: move.pia -->
<!-- expect: fail -->
```ocaml
let theory Tank = sig
  (** A tank, whatever it is made of. *)
  let sort tank

  let spec empty : tank
  (** How much is in it, in litres. *)
  let spec level : (t : tank) -> int

  let spec fill : (t : tank) -> (n : int) -> tank
    requires 0 <= n && level t + n <= 1000
  let spec draw : (t : tank) -> (n : int) -> tank
    requires 0 <= n && n <= level t

  let axiom limits (t : tank) ensures 0 <= level t && level t <= 1000
  let axiom empty_level ensures level empty = 0
  let axiom fill_level (t : tank) (n : int)
    requires 0 <= n && level t + n <= 1000
    ensures level (fill t n) = level t + n
  let axiom draw_level (t : tank) (n : int)
    requires 0 <= n && n <= level t
    ensures level (draw t n) = level t - n
end

(** One way to be a tank: a number of litres. *)
let amount = type { litres : int where 0 <= litres && litres <= 1000 }

let model number : Tank = struct
  let sort tank = amount
  let spec empty : amount = { litres = 0 }
  let spec level (t : amount) : int = t.litres
  let spec fill (t : amount) (n : int) : amount =
    if 0 <= n && t.litres + n <= 1000 then { litres = t.litres + n } else t
  let spec draw (t : amount) (n : int) : amount =
    if 0 <= n && n <= t.litres then { litres = t.litres - n } else t
end

(** What is in the tank of each name. *)
let water (id : int) : mutable Tank.tank = Tank.empty

(** The first name that nobody has had. *)
let next : mutable int
  invariant forall (k : int). k >= next ==> unused k
= 0

(** The far end of a cable: where its tank is connected, and which one it is. *)
let valve = type { port : u8; spec id : int }

let connect (port : u8) : valve @changes(water result.id, next)
  ensures old (unused result.id) && unused result.id = false
  ensures Tank.level (water result.id) = 0
= water next <- Tank.empty;
  next <- next + 1;
  { port = port; id = next - 1 }

let pour (v : borrowed valve) (n : int{0..1000}) : unit @changes(water v.id)
  requires unused v.id = false && Tank.level (water v.id) + n <= 1000
  ensures water v.id = Tank.fill (old (water v.id)) n
= water v.id <- Tank.fill (water v.id) n

let take_out (v : borrowed valve) (n : int{0..1000}) : unit @changes(water v.id)
  requires unused v.id = false && n <= Tank.level (water v.id)
  ensures water v.id = Tank.draw (old (water v.id)) n
= water v.id <- Tank.draw (water v.id) n

let move (from : borrowed valve) (to : borrowed valve) (n : int{0..1000}) : unit
  @changes(water from.id, water to.id)
  requires unused from.id = false && unused to.id = false
  requires n <= Tank.level (water from.id) && Tank.level (water to.id) + n <= 1000
  ensures Tank.level (water to.id) = old (Tank.level (water to.id)) + n
= take_out from n; pour to n
```

```console
$ piac --verify --no-lint move.pia
...
move.pia:69:3: failed: the postcondition holds [the solver gave up: smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)]
...
```

Pia can't find the proof, and it can't show a counterexample either. So think of one. What if somebody calls `move hill hill 50`? Water goes out, the same water comes back in, and the tank has just what it had before.

Nothing says that `from` and `to` are two different tanks. If you meant that they are, write it down, and then it proves:

```text
  requires from.id <> to.id
```

It's an easy case to miss in any program that moves things from one place to another. Think of a bank transfer from an account to itself.

## Many hands

Now for the harder one. The pump fills a tank from its own thread, and somebody in the street opens the tap. Neither waits for the other. We've [used a lock](together.md) for that, and with a lock you always know what's there while you hold it. But a real tank has no lock. The pump looks at the gauge, sees that there's room, and pours. Between the look and the pour, someone may have opened the tap.

Is that all right? For the pump it is. A tap can only make more room. What the pump saw may be out of date, but what it *concluded* still holds.

And for the tap? If there's one tap, it's all right as well, for the same reason the other way round. The pump can only add water.

What if there are two taps?

<!-- example: street.pia -->
<!-- expect: fail -->
```ocaml
@trusted

let theory Tank = sig
  (** A tank, whatever it is made of. *)
  let sort tank

  let spec empty : tank
  (** How much is in it, in litres. *)
  let spec level : (t : tank) -> int

  let spec fill : (t : tank) -> (n : int) -> tank
    requires 0 <= n && level t + n <= 1000
  let spec draw : (t : tank) -> (n : int) -> tank
    requires 0 <= n && n <= level t

  let side pump = fill
  let side tap @many = draw

  let axiom limits (t : tank) ensures 0 <= level t && level t <= 1000
  let axiom empty_level ensures level empty = 0
  let axiom fill_level (t : tank) (n : int)
    requires 0 <= n && level t + n <= 1000
    ensures level (fill t n) = level t + n
  let axiom draw_level (t : tank) (n : int)
    requires 0 <= n && n <= level t
    ensures level (draw t n) = level t - n
end

(** One way to be a tank: a number of litres. *)
let amount = type { litres : int where 0 <= litres && litres <= 1000 }

let model number : Tank = struct
  let sort tank = amount
  let spec empty : amount = { litres = 0 }
  let spec level (t : amount) : int = t.litres
  let spec fill (t : amount) (n : int) : amount =
    if 0 <= n && t.litres + n <= 1000 then { litres = t.litres + n } else t
  let spec draw (t : amount) (n : int) : amount =
    if 0 <= n && n <= t.litres then { litres = t.litres - n } else t
end

(** What is in the tank of each name. *)
let water (id : int) : mutable Tank.tank = Tank.empty

(** The pump's end, and a tap's. *)
let pump = type { port : u8; spec id : int } @linear @sealed @side(Tank.pump id)
let tap = type { port : u8; spec id : int } @linear @sealed @side(Tank.tap id)
let ends = type { pump : pump; tap : tap }

let connect (port : u8) : ends @changes(water result.pump.id)
  ensures result.pump.id = result.tap.id
= let spec i : int = fresh water in
  water i <- Tank.empty;
  { pump = { port = port; id = i }; tap = { port = port; id = i } }

(** The gauge on the tank's wall. *)
let read_gauge (port : u8) : int{0..1000}
  ensures true
= extern "gauge_read"

(** Is there room for n litres? *)
let has_room (p : borrowed pump) (n : int{0..1000}) : bool
  ensures result ==> Tank.level (water p.id) + n <= 1000
= let now = read_gauge p.port in
  assume (now + n <= 1000 ==> Tank.level (water p.id) + n <= 1000);
  now + n <= 1000

let pour (p : borrowed pump) (n : int{0..1000}) : unit @changes(water p.id)
  requires Tank.level (water p.id) + n <= 1000
= water p.id <- Tank.fill (water p.id) n

(** The pump's own thread. *)
let run_pump (p : borrowed pump) : unit @changes(water p.id)
= for i in 0 .. 100 do
    if has_room p 50 then pour p 50
  done

(** Is there enough for n litres? *)
let holds (t : borrowed tap) (n : int{0..1000}) : bool
  ensures result ==> Tank.level (water t.id) >= n
= let now = read_gauge t.port in
  assume (now >= n ==> Tank.level (water t.id) >= n);
  now >= n

let take_out (t : borrowed tap) (n : int{0..1000}) : unit @changes(water t.id)
  requires n <= Tank.level (water t.id)
= water t.id <- Tank.draw (water t.id) n

(** Somebody opens the tap. *)
let run_tap (t : borrowed tap) : unit @changes(water t.id)
= if holds t 20 then take_out t 20
```

The two lines at the start that say `side` are new. They say who may do what. One holder may `fill`, and that's the pump. Any number may `draw`, because of the `@many`. The types `pump` and `tap` are marked with the side that they stand for, and since they're `@linear` and `@sealed`, nobody can copy a pump or make one up.

From then on Pia checks every promise about the water against what the others may do. Is it still true after somebody else has taken a step?

```console
$ piac --verify --no-lint street.pia
...
street.pia:80:3: failed: this still holds after the step 'draw', which another thread may take [the solver gave up: smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)]
...
```

That's the promise of `holds`. There are 20 litres left. Two people look at the gauge at the same moment, both see enough for themselves, and both open the tap. The second one gets air.

`has_room` makes the same kind of promise, and it proves, because there's only one pump. Take `@many` off the tap, and `holds` proves too:

```text
  let side tap = draw
```

Then `connect` hands out one tap and there will never be a second, and Pia sees to that. If the town does need two, looking first and drawing later is no good. The look and the draw have to be one step that nobody can get in between, and for that you need a lock, or a single thread that serves all the taps.

You'll have met this kind of mistake in other places. Two people book the last seat, or a file is there when you check and gone when you open it. Tests hardly ever find it, because both have to come in the same instant.

## What we took on trust

`street.pia` has `@trusted` at the top, and two lines with `assume`. They say that what the gauge shows is what's in the tank. Pia can't know that, since it's a fact about a float on an arm. All the rest is proved from it, and the trust report lists both lines for whoever installs the gauge.

An `assume` like these is held to the same rule as a promise. You can't assume something that another thread could make untrue a moment later and then go on as if it stood.

There's more to this than we have room for. An interface can list such a state so that other modules can use it in their contracts, and a concept can say which state its functions change. [Theories](../theories.md#a-state-with-a-name-of-its-own) has the details.

## Which one to use

- If one value holds all there is to know, keep it in the value. It's the simplest.
- If you hand out handles, and contracts must speak of what's behind each one, declare a state for each name.
- Put `@changes` on every function that touches such a state, so that the others stay known.
- When a function takes two handles, ask what happens if they're the same one.
- If two threads share it, use a lock. If you can't, say what each side may do, and promise only what the other side can't spoil.

## Try it

1. In `morning.pia`, put the mistake right, and then take `@changes` off `pour` and `take_out`. What does Pia no longer know, and about which tank?
2. Add `assert hill.id <> town.id;` to `morning`. Why is that provable?
3. In `street.pia`, take `@many` off the tap and give it to the pump. What goes wrong now? Tell the story of how it happens.
4. Let `pour` in `street.pia` promise `Tank.level (water p.id) >= n`. It has just poured in that much, so why isn't it true?
