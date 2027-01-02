# Code that meets a theory

At the end of the last chapter we had a theory that says what a tank is, lemmas that are true of every tank, and no link from any of it to the program. The program has a `pour` and the theory has a `fill`. You and I can see that they're meant to be the same thing. Nobody has checked.

In this chapter we ask Pia to check it.

## A pour that does nothing

Here's the theory with its model, and below them the code that runs. The pump's manual says that it can't move more than 500 litres in one go, so whoever wrote `pour` left bigger orders alone:

<!-- example: pump.pia -->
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

(** The tank in the program: a number, and the tank that it stands for. *)
let store = type { litres : int{0..1000}; spec is : Tank.tank }
  where int litres = Tank.level is
  @refines(Tank.tank, stands_for)

let spec stands_for (s : store) : Tank.tank = s.is

let fresh () : store @implements(Tank.empty)
= { litres = 0; is = Tank.empty }

let litres_in (s : store) : int{0..1000} @implements(Tank.level)
= s.litres

let pour (s : inout mutable store) (n : int{0..1000}) : unit @implements(Tank.fill)
  requires s.litres + n <= 1000
= if n > 500 then ()
  else s <- { litres = s.litres + n; is = Tank.fill s.is n }

let take_out (s : inout mutable store) (n : int{0..1000}) : unit @implements(Tank.draw)
  requires n <= s.litres
= s <- { litres = s.litres - n; is = Tank.draw s.is n }
```

Read `pour` as a caller would. Nothing overflows, and the level stays in its range. Ask for 600 litres, though, and you get none, and nobody tells you. You could have caught it with an `ensures` about the level, if you had thought to write one. Nobody did.

Pia catches it all the same:

```console
$ piac --verify pump.pia
...
pump.pia:50:62: failed: 'pour' implements 'Tank.fill'
  counterexample in the model 'number': s.litres = 31, s.is.litres = 31, n = 527
...
```

The numbers on the last line come from the model: 31 litres in the tank, and an order for 527.

## How the two are tied together

Three things in that file are new.

The first is the field `spec is : Tank.tank`. Beside the number of litres, each `store` carries the tank that it stands for, the one the theory talks about. It's a `spec` field, so it exists only while Pia is proving things. The compiled program has a number and nothing else. The `where` line says how the two belong together: the number that we keep is the level of the tank that we stand for.

The second is `@refines(Tank.tank, stands_for)`. It says that a `store` is one way to have a `Tank.tank`, and that `stands_for` tells you which tank a given store is.

The third is `@implements`. `pour` is marked `@implements(Tank.fill)`, and from that Pia writes a postcondition for you:

```text
stands_for s = Tank.fill (stands_for (old s)) n
```

In words: after the call, the store stands for the tank you get by filling the one that it stood for before. You don't write that line, so you can't get it wrong, and it's the same line whoever implements `fill`. That's the goal which failed.

To mend it, take the limit out of `pour`. If the pump really can't move more than 500 litres, then say so where the caller can see it, with `requires n <= 500`. Ours can, if it runs for longer, and the whole program is this:

<!-- example: store.pia -->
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

(** The tank in the program: a number, and the tank that it stands for. *)
let store = type { litres : int{0..1000}; spec is : Tank.tank }
  where int litres = Tank.level is
  @refines(Tank.tank, stands_for)

let spec stands_for (s : store) : Tank.tank = s.is

let fresh () : store @implements(Tank.empty)
= { litres = 0; is = Tank.empty }

let litres_in (s : store) : int{0..1000} @implements(Tank.level)
= s.litres

let pour (s : inout mutable store) (n : int{0..1000}) : unit @implements(Tank.fill)
  requires s.litres + n <= 1000
= s <- { litres = s.litres + n; is = Tank.fill s.is n }

let take_out (s : inout mutable store) (n : int{0..1000}) : unit @implements(Tank.draw)
  requires n <= s.litres
= s <- { litres = s.litres - n; is = Tank.draw s.is n }

(** A day: a delivery in the morning, and two houses that draw. *)
let spec day (t : Tank.tank) : Tank.tank
  requires 100 <= Tank.level t && Tank.level t <= 700
= Tank.draw (Tank.draw (Tank.fill t 300) 200) 200

let lemma day_costs (t : Tank.tank) : unit
  requires 100 <= Tank.level t && Tank.level t <= 700
  ensures Tank.level (day t) = Tank.level t - 100
= ()

(** The same day, in the program. *)
let run_day (s : inout mutable store) : unit
  requires 100 <= Tank.level (stands_for s) && Tank.level (stands_for s) <= 700
  ensures stands_for s = day (stands_for (old s))
= pour s 300; take_out s 200; take_out s 200
```

Each function that changes the store takes the same step twice, once in the number and once in the tank that it stands for. If you forget either of them, the two no longer agree, and the `where` line fails.

There's a goal for each function with a mark, by name:

```console
$ piac --verify --trust-report store.pia
store.pia:40:3: the theory 'Tank.tank' is refined by 'store': 4 operations proved
  'fresh' implements 'Tank.empty'
  'litres_in' implements 'Tank.level'
  'pour' implements 'Tank.fill'
  'take_out' implements 'Tank.draw'
0 trusted items
...
```

## What the lemmas are good for now

Look at the end of that file. `day` and `day_costs` are from the last chapter, and they know nothing about this program. `run_day` is the program: it calls `pour` and `take_out`, and it promises that what it does to the store is what `day` does to a tank.

There's no proof to write. Each call says which step of the theory it took, so three calls make three steps, and those three are what `day` is. Now everything that we ever prove about `day` is true of `run_day`, and `day_costs` is the first of them: a day costs the store 100 litres.

That's the connection that was missing. You think about tanks in the theory, where it's easy, and the marks carry the answer over to the code.

## Change the tank and keep the program

Suppose the number has to go. The real tank has two halves, the lower one fills first, and the program should keep track of both. So we write another `store`:

<!-- example: halves.pia -->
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

(** The tank in the program: two halves, and the lower one fills first. *)
let store = type { low : int{0..500}; high : int{0..500}; spec is : Tank.tank }
  where int low + int high = Tank.level is
  @refines(Tank.tank, stands_for)

let spec stands_for (s : store) : Tank.tank = s.is

let fresh () : store @implements(Tank.empty)
= { low = 0; high = 0; is = Tank.empty }

let litres_in (s : store) : int{0..1000} @implements(Tank.level)
= s.low + s.high

let pour (s : inout mutable store) (n : int{0..1000}) : unit @implements(Tank.fill)
  requires s.low + s.high + n <= 1000
= let all : int{0..1000} = s.low + s.high + n in
  if s.low + n <= 500 then s <- { low = s.low + n; high = s.high; is = Tank.fill s.is n }
  else s <- { low = 500; high = all - 500; is = Tank.fill s.is n }

let take_out (s : inout mutable store) (n : int{0..1000}) : unit @implements(Tank.draw)
  requires n <= s.low + s.high
= if n <= s.high then s <- { low = s.low; high = s.high - n; is = Tank.draw s.is n }
  else s <- { low = s.low + s.high - n; high = 0; is = Tank.draw s.is n }

(** A day: a delivery in the morning, and two houses that draw. *)
let spec day (t : Tank.tank) : Tank.tank
  requires 100 <= Tank.level t && Tank.level t <= 700
= Tank.draw (Tank.draw (Tank.fill t 300) 200) 200

let lemma day_costs (t : Tank.tank) : unit
  requires 100 <= Tank.level t && Tank.level t <= 700
  ensures Tank.level (day t) = Tank.level t - 100
= ()

(** The same day, in the program. *)
let run_day (s : inout mutable store) : unit
  requires 100 <= Tank.level (stands_for s) && Tank.level (stands_for s) <= 700
  ensures stands_for s = day (stands_for (old s))
= pour s 300; take_out s 200; take_out s 200
```

The type is different, and so is every function that touches it. `pour` has a decision to make that it didn't have before. But from `day` to the end of the file, not a letter has changed, and it proves as it did:

```console
$ piac --verify halves.pia
...
halves.pia:74:3: proved: the postcondition holds [smt]
...
```

`run_day` only ever spoke about `stands_for s`. It never asked how many numbers there are in a store. Had it said `s.litres` in its contract, it would have broken here.

## Nothing left out

What if you write a `store` and forget that tanks can be drawn from? Take `take_out` away from the program above and try:

<!-- example: missing.pia -->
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

(** The tank in the program: a number, and the tank that it stands for. *)
let store = type { litres : int{0..1000}; spec is : Tank.tank }
  where int litres = Tank.level is
  @refines(Tank.tank, stands_for)

let spec stands_for (s : store) : Tank.tank = s.is

let fresh () : store @implements(Tank.empty)
= { litres = 0; is = Tank.empty }

let litres_in (s : store) : int{0..1000} @implements(Tank.level)
= s.litres

let pour (s : inout mutable store) (n : int{0..1000}) : unit @implements(Tank.fill)
  requires s.litres + n <= 1000
= s <- { litres = s.litres + n; is = Tank.fill s.is n }
```

```console
$ piac --verify missing.pia
missing.pia:40:3: error: 'store' refines 'Tank.tank', and nothing implements 'Tank.draw': write a function of that name, mark one with '@implements(Tank.draw)', or, if it is there only to specify, mark it '@spec_only' in the theory
    @refines(Tank.tank, stands_for)
    ^
```

So `@refines` is a promise about the whole theory. The last piece of advice in the message is for names that only help you to describe a thing, such as the highest level a tank has ever had. No program needs to compute that, and `@spec_only` on it in the theory says so.

If a function can fail, and returns a `result`, then the postcondition is about `Ok`. What happens to the store when it returns an `Err` is for you to say, in an `ensures` of your own.

And if the water is handled by [C code](foreign.md)? You can mark the functions that call it in the same way. But Pia can't look inside the C, so the trust report then counts them as trusted and not as proved, and names the C function that each one rests on.

## Which one to use

- If nothing else in the program depends on what the theory says, a contract on the function is enough.
- If you have a theory and code that is meant to follow it, tie them together with `@refines` and `@implements`. Don't leave it to the names.
- Write what callers promise and rely on in terms of the theory, `Tank.level (stands_for s)`, and keep the fields out of it. Then you can change the fields.
- Put a limit of the machine in a `requires`, or return an error. Don't skip the work quietly.

## Try it

1. In `store.pia`, let `litres_in` never say more than 990, because the gauge on the wall stops there. Which goal fails?
2. Leave `is` as it was in `take_out`, and change only `litres`. Two goals fail. What does each of them say?
3. Write a `run_two_days` which promises `day (day (stands_for (old s)))`. What does it need in `requires`?
4. Add the step `spill` from the last chapter to the theory, and a function `empty_out` that implements it. What does Pia say between the two?
