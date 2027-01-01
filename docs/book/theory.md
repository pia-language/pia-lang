# What a tank is

Our tank has been a number, a record, a value that a module keeps, and something behind a lock. Each time we proved things about it, and each time we proved them about *that* tank. But most of what we know about tanks has nothing to do with how the program stores one. Water that goes in can come out again. You can't draw more than there is.

In this chapter we write down what a tank is, without saying what it's made of. Then whatever we prove is true of every tank there can be.

## Names without definitions

A spec function gives an idea a name and a definition. A *theory* gives a group of ideas names, and says how they belong together, with no definitions at all:

<!-- example: tank.pia -->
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
```

A theory looks like a concept, and it's easy to read as one. `let sort tank` says that there is such a thing as a tank. You aren't told what it is. `empty` is one of them, and you can ask any of them for its `level`, `fill` it and `draw` from it. None of these has a body.

What they mean is in the *axioms*. An axiom is a statement that everyone may use and that nobody proves from anything else. These four say what you would tell somebody who had never seen a tank: the level stays between nothing and a thousand litres, an empty tank has none, filling adds and drawing takes away.

The `requires` on `fill` and `draw` are *guards*. You can't draw water that isn't there, so a sentence that does so makes no sense, and Pia will want a proof of the guard wherever the step is taken. You write it once, here, and it holds everywhere.

Pia has an objection, though:

```console
$ piac --verify tank.pia
tank.pia:1:1: error: the theory 'Tank' has axioms and no model, so its axioms are trusted: give it a model, 'let model m : Tank = struct ... end', or mark the file '@trusted' on a line of its own
  let theory Tank = sig
  ^
```

## Why you can't just say anything

We have met `@trusted` before, and we know what it means: you're about to take something on somebody's word. What could go wrong with four sentences as plain as these?

Say we forget the guard on `fill`. It's an easy thing to forget, and the axiom still looks right:

<!-- example: nonsense.pia -->
```ocaml
@trusted

let theory Tank = sig
  (** A tank, whatever it is made of. *)
  let sort tank

  let spec empty : tank
  (** How much is in it, in litres. *)
  let spec level : (t : tank) -> int

  let spec fill : (t : tank) -> (n : int) -> tank
  let spec draw : (t : tank) -> (n : int) -> tank
    requires 0 <= n && n <= level t

  let axiom limits (t : tank) ensures 0 <= level t && level t <= 1000
  let axiom empty_level ensures level empty = 0
  let axiom fill_level (t : tank) (n : int)
    requires 0 <= n
    ensures level (fill t n) = level t + n
  let axiom draw_level (t : tank) (n : int)
    requires 0 <= n && n <= level t
    ensures level (draw t n) = level t - n
end

let lemma nonsense (t : Tank.tank) : unit
  ensures 1 = 2
= assert Tank.level (Tank.fill t 2000) >= 2000
```

Look at what the lemma at the end claims, and then at the report:

```console
$ piac --verify nonsense.pia
...
nonsense.pia:26:3: proved: the postcondition holds [smt]
3 proved, 0 failed, 0 skipped
```

Pia has proved that one is two. And it's right to, given what we told it. One axiom says that no tank holds more than 1000 litres. Another says that if you fill it with 2000, it holds at least 2000. Both can't be true, and from two statements that can't both be true you can prove anything you like. Every proof that uses this theory is now worth nothing, and not one of them will fail.

That's why Pia asks for a model.

## Show me one

A *model* is an example. It picks something for a tank to be, gives every name a definition, and then Pia proves each axiom about it. If there is even one thing that does all that the axioms say, then the axioms can't contradict each other.

The simplest tank is a number of litres:

<!-- example: day.pia -->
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

(** What goes in can come out again. *)
let lemma in_and_out (t : Tank.tank) (n : int) : unit
  requires 0 <= n && Tank.level t + n <= 1000
  ensures Tank.level (Tank.draw (Tank.fill t n) n) = Tank.level t
= ()

(** A day: a delivery in the morning, and two houses that draw. *)
let spec day (t : Tank.tank) : Tank.tank
  requires 100 <= Tank.level t && Tank.level t <= 700
= Tank.draw (Tank.draw (Tank.fill t 300) 200) 200

let lemma day_costs (t : Tank.tank) : unit
  requires 100 <= Tank.level t && Tank.level t <= 700
  ensures Tank.level (day t) = Tank.level t - 100
= ()
```

```console
$ piac --verify day.pia
...
day.pia:18:5: proved: the model 'number' meets the axiom 'Tank.fill_level' [presburger]
...
```

There is a line like that for each axiom. Now nothing is trusted, and the file doesn't need the mark.

What would have happened to our mistake? With the guard left out and the same model, the report says:

```text
failed: the model 'number' meets the axiom 'Tank.fill_level'
  counterexample: t.litres = 1000, n = 1
```

A full tank, and one litre more. It took no insight to find that, only an example to try the sentence on.

## Proving things about every tank

Look at the two lemmas at the end of `day.pia`. `in_and_out` says that if you fill a tank and draw the same amount, you're back at the level where you started. `day` describes a whole day, and `day_costs` says what it does to the level.

Neither of them knows about the model. Inside them a tank is just a tank, and all that Pia has to go on is the axioms. So they don't only hold for a number of litres. They hold for anything that meets the axioms.

Here's another tank, in two halves, where the lower one fills first. A theory can have as many models as you like, so this could go in the same file. Here it is with the theory alone:

<!-- example: stacked.pia -->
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

(** Another way: two halves, and the lower one fills first. *)
let halves = type { low : int; high : int }
  where 0 <= low && low <= 500 && 0 <= high && high <= 500

let model stacked : Tank = struct
  let sort tank = halves
  let spec empty : halves = { low = 0; high = 0 }
  let spec level (t : halves) : int = t.low + t.high
  let spec fill (t : halves) (n : int) : halves =
    if n < 0 || t.low + t.high + n > 1000 then t
    else if t.low + n <= 500 then { low = t.low + n; high = t.high }
    else { low = 500; high = t.low + t.high + n - 500 }
  let spec draw (t : halves) (n : int) : halves =
    if n < 0 || n > t.low + t.high then t
    else if n <= t.high then { low = t.low; high = t.high - n }
    else { low = t.low + t.high - n; high = 0 }
end
```

This one is more trouble to describe, and its four axioms prove too. Everything we said about a day is true of it, and we don't have to say it again, or even look.

The guards work in the lemmas as they do anywhere else. Suppose we allow a day to start with 50 litres in the tank:

<!-- example: thirsty.pia -->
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

(** A day: a delivery in the morning, and two houses that draw. *)
let spec day (t : Tank.tank) : Tank.tank
  requires 50 <= Tank.level t && Tank.level t <= 700
= Tank.draw (Tank.draw (Tank.fill t 300) 200) 200

let lemma day_costs (t : Tank.tank) : unit
  requires 50 <= Tank.level t && Tank.level t <= 700
  ensures Tank.level (day t) = Tank.level t - 100
= ()
```

```console
$ piac --verify thirsty.pia
...
  counterexample in the model 'number': t.litres = 50
...
```

After the delivery there are 350 litres, and two houses want 400. Notice where the counterexample comes from. A tank that could be anything is hard to give an example of, so Pia looks for one in the model. That's the second thing a model is good for.

## What a theory is for

Do you need this for one tank in one program? No. A number with a range did the job for half this book, and it's simpler. A theory pays when the thing is complicated and what you can say about it is short.

Take a map from names to tanks. Underneath there are buckets, or a tree, with pages of invariants. From outside, it's "what you put in under a name is what you get out under that name", and a few lines more. If the proofs of your program had to look at the buckets, they would be slow, and they'd break whenever somebody changed them. With a theory in between, the map is proved against those few lines once, and your program is proved against them too. Neither side sees the other. It's the wall from the last chapter, built around an idea in place of a function.

The library's maps and its memory are built that way. You have been using theories since the chapter on memory.

## Which one to use

- If a range or a plain contract can say it, do that.
- If it needs a name and has a clear definition, write a spec function.
- If several things belong together, and what you can say about them is much shorter than how they work, write a theory.
- Always give it a model. If you can't think of one, ask yourself whether the axioms can all be true.
- Put a guard on every step that isn't always possible.

## Try it

1. Write a lemma which says that two deliveries, of `a` litres and then of `b`, leave the tank at the same level as one delivery of both together. What does it need in `requires`?
2. Try to prove that two tanks with the same level are the same tank. Why should that fail? Look at `stacked.pia` before you answer.
3. Add a step `spill`, which empties the tank. Does it need a guard? Write its axiom, and give it a definition in the model.
4. Add an axiom that says you can always draw 10 litres. Which goal fails, and what's the counterexample?

We now know what a tank is, and we have a program full of code that handles water. Nothing connects the two yet. That's the next chapter.
