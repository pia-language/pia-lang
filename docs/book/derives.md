# Code that reads your types

The controller keeps what its sensors said in a record, with a field for each tank. Before it starts the pump it asks whether all of them have room:

<!-- example: by_hand.pia -->
```ocaml
let litres = int{0..1000}

(** What the sensors said at one moment. *)
let levels = type { hill : litres; town : litres; mill : litres; school : litres }

(** Is every tank below 950 litres? *)
let safe (now : levels) : bool
  ensures result <==> now.hill < 950 && now.town < 950 && now.mill < 950
= now.hill < 950 && now.town < 950 && now.mill < 950
```

It proves. Now look for the school.

Somebody added the new tank to the record last week, and this function never heard of it. The contract didn't either. Pia proved exactly what it was asked to prove, which is that three of the four tanks have room. A proof can't tell you about something that nobody mentioned.

What we meant was "every tank in the record". A metaprogram can say that, because it can look at the record.

## Deriving

You have used this already. In [the chapter on generics](generics.md) we put `@derive(eq, ord, add)` on a type, and after that its values could be compared and added. It's useful on records too. Two records can't be compared until you ask for it:

<!-- example: changed.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

(** What the sensors said at one moment. *)
let levels = type { hill : litres; town : litres; mill : litres }

let changed (before : levels) (after : levels) : bool
= before <> after
```

```console
$ piac --verify changed.pia
changed.pia:7:10: error: comparing records of type levels with '<>' needs 'eq_levels'; add @derive(eq) to 'levels'
  = before <> after
           ^
```

Put `@derive(eq)` after the type and it proves. What `@derive(eq)` does is no secret: it calls a metaprogram named `derive_eq`, gives it the type, and adds what comes back to your program. Here that's a function `eq_levels` that compares field by field, with a contract that says so.

There's nothing special about `eq`. Any metaprogram whose name begins with `derive_` will do, so we can write our own.

## A derive of our own

<!-- example: safe.pia -->
```ocaml
let litres = int{0..1000}

(** Writes safe_t: is every tank in t below 950 litres? *)
let meta derive_safe = let (t) =>
  let f = concat "safe_" (name t) in
  let each = map (let (tank) => `( $!now.$tank < 950 )) (fields t) in
  let all = fold (let (a) (b) => `( $a && $b )) `( true ) each in
  `(
    let $f ($!now : $t) : bool
      ensures $!result <==> $all
    = $all
  )

(** What the sensors said at one moment. *)
let levels = type { hill : litres; town : litres; mill : litres } @derive(safe)

let may_pump (now : levels) : bool
  ensures result ==> now.mill < 950
= safe_levels now
```

Let's read `derive_safe` from the top.

- `name t` is the name of the type as a string, so `f` is `"safe_levels"`.
- `fields t` is the list of the names of its fields. For each of them `map` makes a small piece of code, such as `now.hill < 950`.
- `fold` joins the pieces with `&&`. It starts with `true`, so that a record without fields would be fine too.
- The quote at the end is the function, and `$all` goes into it twice, once in the contract and once in the body.

`$!now` is the plain name `now`. It has to be, because the pieces and the function around them are made in different quotes, and they must mean the same `now`.

Add `school : litres` to the record, and change nothing else. `safe_levels` checks the school too. `may_pump` goes on being proved, and you could now promise `now.school < 950` there and that would prove as well. It isn't possible any more to add a tank and forget the check.

## When the fields aren't alike

Records don't stay so tidy. Someone adds a switch:

```text
let levels = type { hill : litres; town : litres; mill : litres; by_hand : bool } @derive(safe)
```

Now the derive writes `now.by_hand < 950`, and that makes no sense:

```text
error: '<' needs integer operands, found bool and i32
```

You can't get nonsense past Pia this way, since the code that was made is checked like any other. But it would be better to leave the switch out. `field_type` gives the type of a field, and `filter` keeps the ones we want:

<!-- example: safe_tanks.pia -->
```ocaml
let litres = int{0..1000}

(** Writes safe_t: is every tank in t below 950 litres? *)
let meta derive_safe = let (t) =>
  let f = concat "safe_" (name t) in
  let tanks = filter (let (field) => name (field_type t field) = "litres") (fields t) in
  let each = map (let (tank) => `( $!now.$tank < 950 )) tanks in
  let all = fold (let (a) (b) => `( $a && $b )) `( true ) each in
  `(
    let $f ($!now : $t) : bool
      ensures $!result <==> $all
    = $all
  )

(** What the sensors said at one moment. *)
let levels = type { hill : litres; town : litres; mill : litres; by_hand : bool } @derive(safe)

let may_pump (now : levels) : bool
  ensures result ==> now.mill < 950
= safe_levels now
```

Be careful with a `filter`, though. What it leaves out, it leaves out silently, and then we're back where we started. If a tank should ever have a type that isn't called `litres`, it won't be checked. When you can't be sure, `fail` with a message on any field that you don't know.

## Operators of your own

A metaprogram can stand behind an operator as well. In this program we often pour water into a tank and let the rest run over, and `pour_over (pour_over level 200) 300` is no pleasure to read. So we give it a sign:

<!-- example: rain.pia -->
```ocaml
let litres = int{0..1000}

(** Pour b into a, and let what doesn't fit run over. *)
let meta operator ( +~ ) : prec 6 left = let (a) (b) => `( pour_over $a $b )

let pour_over (level : litres) (inflow : litres) : litres
  ensures result = (if level + inflow > 1000 then 1000 else level + inflow)
= if level + inflow > 1000 then 1000 else level + inflow

let rainy_day (level : litres) : litres
  ensures result >= level
= level +~ 200 +~ 300
```

`( +~ )` is the operator. `prec 6 left` says how tightly it binds and from which side, which is the same as for `+`. So `level +~ 200 +~ 300` means `(level +~ 200) +~ 300`. And what it does is put a call in its place.

`+` itself is made like this. There are no operators built into Pia, only declarations like this one that are there before your program begins.

The work is done in an ordinary function with a contract, and the operator is only another way to write the call. Keep it so. The function has a name that can be looked up, and when a proof fails, the message is about something that you can read.

An operator is easy to write and hard to guess. People know what `+` means, and nobody knows what `+~` means until they have been told. One or two in a program that uses them everywhere are a help. Ten are a puzzle.

## Which one to use

- If something should hold for every field of a type, derive it. Then the next field is covered too.
- Look for a derive in the library before you write one. There's one for JSON, one for hashing, and one for random values to test with.
- When a derive meets a field that it doesn't understand, let it fail.
- Declare an operator when the same function is used all over and the expressions get nested. Let it call a function with a contract.

## Try it

1. Add the school to `safe.pia`, and let `may_pump` promise something about it.
2. Write `derive_highest`, which makes a function that gives the highest of all the levels in a record. What should it promise about each field?
3. Give `rain.pia` an operator `-~`, which takes water out and stops at an empty tank. Is `level +~ 200 -~ 200` the same as `level`? Ask Pia.
4. Change `safe_tanks.pia` so that it fails with a message when a field is neither `litres` nor `bool`.
