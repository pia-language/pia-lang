# Programs that write programs

Every tank in the town has a gauge on its side, marked in centimetres. The tanks are different shapes, so a centimetre is four litres in one and ten in another. And so the program has a function for each:

<!-- example: by_hand.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let hill_litres (cm : int{0..250}) : litres
  ensures result = cm * 4
= cm * 4

let town_litres (cm : int{0..100}) : litres
  ensures result = cm * 10
= cm * 10

let mill_litres (cm : int{0..200}) : litres
  ensures result = cm * 5
= cm * 4
```

You know how that came about. Somebody wrote the first one, copied it twice and changed the numbers, all but one of them. Pia finds it, because the contract was changed and the body wasn't:

```console
$ piac --verify by_hand.pia
...
by_hand.pia:12:3: failed: the postcondition holds
  counterexample: cm = 8
...
```

But there are ten tanks, and next year there will be twelve. What we'd like is to write the function once, with holes in it, and have the rest written for us.

Couldn't one function do, with the numbers as parameters? Often it could, and then that's what you should write. Here we want `int{0..250}` in one type and `int{0..100}` in another, and a name for each, so that nobody can ask the town's gauge about 180 centimetres.

## A function that returns code

A *metaprogram* is a function that runs while your program is being compiled. What it returns is a piece of your program:

<!-- example: gauges.pia -->
```ocaml
let litres = int{0..1000}

(** Writes a function that turns centimetres on a gauge into litres. *)
let meta gauge = let (tank) (height) (per_cm) =>
  let f = concat tank "_litres" in
  `(
    let $f (cm : int{0..$height}) : litres
      ensures $!result = cm * $per_cm
    = cm * $per_cm
  )

gauge "hill" 250 4
gauge "town" 100 10
gauge "mill" 200 5

let all_three (a : int{0..250}) (b : int{0..100}) (c : int{0..200}) : int{0..3000}
= hill_litres a + town_litres b + mill_litres c
```

Most of `gauge` is between a backquote with a bracket and the bracket that closes it. That's a *quote*. What's inside isn't run. It's code, and the quote is a value that holds it. Wherever there's a `$`, something is put in: `$height` and `$per_cm` are the numbers that we pass, and `$f` is the name, which `concat` has made from two strings.

Then `gauge "hill" 250 4`, on a line by itself, is a call. Before anything else happens, Pia runs it, and the function that comes back takes its place. From there on it's as if you had typed it. `all_three` calls `hill_litres` and never knows where it came from.

One thing looks odd, and that's `$!result`. We'll get to it.

## Written by a program, proved like any other

What a metaprogram writes isn't trusted. It goes through the same checks as what you write, and every contract in it is proved. Say that the mill's tank is entered with the wrong number:

<!-- example: wrong_row.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

(** Writes a function that turns centimetres on a gauge into litres. *)
let meta gauge = let (tank) (height) (per_cm) =>
  let f = concat tank "_litres" in
  `(
    let $f (cm : int{0..$height}) : litres
      ensures $!result = cm * $per_cm
    = cm * $per_cm
  )

gauge "hill" 250 4
gauge "town" 100 10
gauge "mill" 200 6

let all_three (a : int{0..250}) (b : int{0..100}) (c : int{0..200}) : int{0..3000}
= hill_litres a + town_litres b + mill_litres c
```

```console
$ piac --verify wrong_row.pia
...
wrong_row.pia:14:1: failed: '*' does not overflow int{0..1000}
  counterexample: cm#3 = 170, result = 1020
...
```

Two hundred centimetres at six litres each is more than the tank can hold. The line that's named is the call, because that's where the mistake is.

This is what sets Pia apart from languages where a macro's output is only as good as the macro. You can get a metaprogram wrong, and you'll hear about it, on the first call that shows it.

You can also check the numbers yourself and say something more useful than a failed goal:

<!-- example: polite.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let meta gauge = let (tank) (height) (per_cm) =>
  let f = concat tank "_litres" in
  if height * per_cm > 1000 then
    fail (concat tank ": a full tank would hold more than 1000 litres")
  else
  `(
    let $f (cm : int{0..$height}) : litres
      ensures $!result = cm * $per_cm
    = cm * $per_cm
  )

gauge "hill" 250 4
gauge "mill" 200 6
```

```console
$ piac --verify polite.pia
polite.pia:15:1: error: the metaprogram 'gauge' failed: mill: a full tank would hold more than 1000 litres
  gauge "mill" 200 6
  ^
```

It's for the convenience of whoever fills in the numbers. If your check is wrong, or you forget it, the proof is still there behind it.

## Names that don't bump into each other

Did you notice `cm#3` in the counterexample? We wrote `cm`.

Code from a quote lands in the middle of other code, and that code has names of its own. If a quote could make a `cm` that happened to catch somebody else's `cm`, you'd have a mistake that can't be seen in either place. So Pia gives each name that a quote introduces a name that's new. The third `gauge` has `cm#3`, and no one else has that.

Once in a while you want the plain name. In an `ensures` we want the `result` that every contract has, and not a fresh one of our own. For that there's `$!`. If you leave it out, this is what you get:

```text
error: unknown name 'result'
```

## A whole table at once

A metaprogram can work on lists, and with `map` it can do something for each element. So the tanks can go in a table:

<!-- example: table.pia -->
```ocaml
let litres = int{0..1000}

let meta gauge = let (tank) (height) (per_cm) =>
  let f = concat tank "_litres" in
  `(
    let $f (cm : int{0..$height}) : litres
      ensures $!result = cm * $per_cm
    = cm * $per_cm
  )

(** One gauge for each row of a table. *)
let meta gauges = let (rows) =>
  map (let (row) => gauge (nth row 0) (nth row 1) (nth row 2)) rows

gauges [["hill"; 250; 4]; ["town"; 100; 10]; ["mill"; 200; 5]]

let all_three (a : int{0..250}) (b : int{0..100}) (c : int{0..200}) : int{0..3000}
= hill_litres a + town_litres b + mill_litres c
```

`gauges` calls `gauge` for each row and gives back a list of functions, and they all become part of the program. Now a new tank is a new row. That's the whole change, and it comes with its proof.

## Work it out beforehand

The tank behind the school is shaped like a funnel. The deeper the water, the wider it is, and turning centimetres into litres takes a multiplication and a division. On the smallest controllers a division is slow, so people use a table with all the answers in it. And where do the numbers in the table come from? From a spreadsheet, usually, and nobody knows which one.

A metaprogram can call the ordinary functions of your program:

<!-- example: funnel.pia -->
```ocaml
let litres = int{0..1000}

(** The litres in a tank shaped like a funnel, filled to a depth in centimetres. *)
let funnel (cm : int{0..100}) : litres
  ensures result = cm * cm / 10
= cm * cm / 10

(** A table with one entry for each centimetre up to the height. *)
let meta table = let (n) (height) =>
  let size = height + 1 in
  let cells = map (let (cm) => funnel cm) (range size) in
  `( let $n : [litres; $size] = [ $cells ] )

table "funnel_litres" 20

let at (cm : int{0..20}) : litres = funnel_litres.[cm]
```

`range size` is the list from 0 up to the last centimetre, and `map` calls `funnel` on each. Those calls happen while the program is compiled. What's left in it is a table of 21 numbers, and `at` only looks one up.

`funnel` is proved before it's called, and its contract counts here too. Ask for a table up to 120 centimetres, and you hear that the funnel isn't that high:

```text
error: the metaprogram 'table' failed: 'funnel' takes cm : int{0..100}, which 101 is not
```

## Seeing what it wrote

When you're not sure what a metaprogram makes, ask with `piac --dump-expanded`. It prints the program after all of them have run, as a tree. It's long, and it's the truth.

## Which one to use

- If an ordinary function can do it, write that. If it only has to work for more than one type, make it [generic](generics.md).
- If you would otherwise write the same thing again and again with other names or other types, write a metaprogram.
- Put a contract in the quote. It costs you one line, and it's proved for everything that's ever made from it.
- Use `fail` to explain a mistake in the input, in the words of the person who made it.
- If you have a table of numbers that came from somewhere, let the program work it out.

## Try it

1. Some tanks can't be emptied all the way: there are always a few litres below the lowest mark. Give `gauge` a fourth number for that. What does the contract say now, and how high may the hill's tank be?
2. In `gauges.pia`, write `result` in place of `$!result` and read the message.
3. Let `at` in `funnel.pia` promise `result = cm * cm / 10`. Does it prove? What does Pia have to look at to know it?
4. Write `sum_at`, which takes a name and a list of tanks, and writes a function that adds up what they all hold at one and the same depth. You'll need `fold` to join the pieces with `+`.

A metaprogram takes what you give it, and so far that was numbers and names. It can also be given your own types, and look at what's in them. That's the next chapter.
