# A language for rules

The person who decides when the valve opens isn't a programmer. She has looked after the tanks for twenty years, and what she wants fits on a card: *below 900, open; below 990, just a trickle; above that, closed.*

Somebody has to turn the card into code, and then it looks like this:

<!-- example: hand.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}
let valve = type | Closed | Trickle | Open

(** What goes through the valve before we look again. *)
let spec flow (v : valve) : int = match v with Closed -> 0 | Trickle -> 10 | Open -> 100

let decide (level : litres) : valve
  ensures level + flow result <= 1000
= if level < 950 then Open
  else if level < 990 then Trickle
  else Closed
```

She could read that, with some help. She couldn't write it. And somebody typed 950:

```console
$ piac --verify hand.pia
hand.pia:8:3: failed: the postcondition holds
  counterexample: level = 917
0 proved, 1 failed, 0 skipped
```

With 917 litres in the tank, an open valve puts in 100 more before we look again, and that's too much.

In this chapter we'll make a small language in which she can write the rules herself. It will have only a few words, and no way to overflow the tank.

## Words first

Start with what it should look like. The card, with as little added as we can manage:

<!-- untested: a piece of the program below -->
```ocaml
controller "decide"
  [ below 900 Open
  ; below 990 Trickle ]
```

A language like this, which lives inside another one and is about one thing only, is called an *embedded domain-specific language*. That's a big name for something small. You have met the parts already. `controller` and `below` are [metaprograms](metas.md), and the rules are a list:

<!-- example: decide.pia -->
```ocaml
let litres = int{0..1000}
let valve = type | Closed | Trickle | Open

(** What goes through the valve before we look again. *)
let spec flow (v : valve) : int = match v with Closed -> 0 | Trickle -> 10 | Open -> 100

(** A rule: under this level, the valve is set like that. *)
let meta below = let (limit) (setting) => [limit; setting]

(** Writes a function that sets the valve by the first rule that fits. *)
let meta controller = let (n) (rules) =>
  let body = fold (let (rest) (rule) =>
    let limit = nth rule 0 in
    let setting = nth rule 1 in
    `( if $!level < $limit then $setting else $rest )) `( Closed ) (reverse rules) in
  `(
    let $n ($!level : litres) : valve
      ensures $!level + flow $!result <= 1000
    = $body
  )

controller "decide"
  [ below 900 Open
  ; below 990 Trickle ]
```

`below` does almost nothing. It puts a limit and a setting side by side. It's there for the reader, because `below 900 Open` says what it means and `[900; Open]` doesn't.

`controller` builds the body from the last rule to the first. It starts with `Closed`, which is what we want if no rule fits, and each step of the `fold` wraps one more `if` around what it has so far. At the end it puts that into a function with a name, a type and a contract. What comes out is the same program that we wrote by hand.

The names `level` and `result` have `$!` in front of them, because the pieces are made in different quotes, and they all have to mean the same `level`.

## A bad rule doesn't compile

The line that matters most is the `ensures`. It isn't on the card, and whoever writes the rules never sees it. But it's in every controller that's ever made in this language. Write 950 now:

<!-- example: too_late.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}
let valve = type | Closed | Trickle | Open

(** What goes through the valve before we look again. *)
let spec flow (v : valve) : int = match v with Closed -> 0 | Trickle -> 10 | Open -> 100

(** A rule: under this level, the valve is set like that. *)
let meta below = let (limit) (setting) => [limit; setting]

(** Writes a function that sets the valve by the first rule that fits. *)
let meta controller = let (n) (rules) =>
  let body = fold (let (rest) (rule) =>
    let limit = nth rule 0 in
    let setting = nth rule 1 in
    `( if $!level < $limit then $setting else $rest )) `( Closed ) (reverse rules) in
  `(
    let $n ($!level : litres) : valve
      ensures $!level + flow $!result <= 1000
    = $body
  )

controller "decide"
  [ below 950 Open
  ; below 990 Trickle ]
```

```console
$ piac --verify too_late.pia
too_late.pia:22:1: failed: the postcondition holds
  counterexample: level = 917
0 proved, 1 failed, 0 skipped
```

It's the same answer as before, and it's at the line where the rules are.

Think of what this changes. When you give people a way to configure a program, you usually give them a way to break it. So there's a page in the manual about what not to do, a check for the worst of it, and a telephone number. Here the rules can be anything at all, and if the program builds, the tank doesn't overflow. We didn't write a check for bad rules. We said what a controller is for.

That works for what we said, and not for anything else. A card with no rules on it also builds: the valve stays closed for ever, and no tank has ever overflowed that way. So say the other half too. Below 200 litres the town runs out of water, and then the valve has to be open:

<!-- example: enough.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}
let valve = type | Closed | Trickle | Open

(** What goes through the valve before we look again. *)
let spec flow (v : valve) : int = match v with Closed -> 0 | Trickle -> 10 | Open -> 100

(** A rule: under this level, the valve is set like that. *)
let meta below = let (limit) (setting) => [limit; setting]

(** Every limit has to be higher than the one before it. *)
let meta rising = let (rules) =>
  fold (let (last) (rule) =>
    let limit = nth rule 0 in
    if limit > last then limit
    else fail (concat "the rule below " (concat limit " is never used, because a rule before it goes higher"))) 0 rules

(** Writes a function that sets the valve by the first rule that fits. *)
let meta controller = let (n) (rules) =>
  let highest = rising rules in
  let body = fold (let (rest) (rule) =>
    let limit = nth rule 0 in
    let setting = nth rule 1 in
    `( if $!level < $limit then $setting else $rest )) `( Closed ) (reverse rules) in
  `(
    let $n ($!level : litres) : valve
      ensures $!level + flow $!result <= 1000
      ensures $!level < 200 ==> $!result = Open
    = $body
  )

controller "decide"
  [ below 150 Open
  ; below 990 Trickle ]
```

```console
$ piac --verify enough.pia
enough.pia:31:1: proved: the postcondition holds [smt]
enough.pia:31:1: failed: the postcondition holds
  counterexample: level = 197
1 proved, 1 failed, 0 skipped
```

These rules open the valve only below 150. At 197 they would let in a trickle while the town is thirsty.

## Mistakes that aren't dangerous

There's something else new in that program, and it's called `rising`. Look at this card:

<!-- example: never.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}
let valve = type | Closed | Trickle | Open

(** What goes through the valve before we look again. *)
let spec flow (v : valve) : int = match v with Closed -> 0 | Trickle -> 10 | Open -> 100

(** A rule: under this level, the valve is set like that. *)
let meta below = let (limit) (setting) => [limit; setting]

(** Every limit has to be higher than the one before it. *)
let meta rising = let (rules) =>
  fold (let (last) (rule) =>
    let limit = nth rule 0 in
    if limit > last then limit
    else fail (concat "the rule below " (concat limit " is never used, because a rule before it goes higher"))) 0 rules

(** Writes a function that sets the valve by the first rule that fits. *)
let meta controller = let (n) (rules) =>
  let highest = rising rules in
  let body = fold (let (rest) (rule) =>
    let limit = nth rule 0 in
    let setting = nth rule 1 in
    `( if $!level < $limit then $setting else $rest )) `( Closed ) (reverse rules) in
  `(
    let $n ($!level : litres) : valve
      ensures $!level + flow $!result <= 1000
      ensures $!level < 200 ==> $!result = Open
    = $body
  )

controller "decide"
  [ below 900 Open
  ; below 500 Trickle ]
```

Nothing can go wrong with the tank here. But whoever wrote the second rule thought that it would do something, and it never will, since anything below 500 is below 900 as well. No proof would tell you, because nothing that we promised is broken. So the language looks for it and says so, in words that fit the card:

```console
$ piac --verify never.pia
never.pia:31:1: error: the metaprogram 'controller' failed: the rule below 500 is never used, because a rule before it goes higher
  controller "decide"
  ^
```

`rising` goes through the rules and remembers the last limit. If the next one isn't higher, it calls `fail`.

Keep these two apart. What must never happen goes into the contract, and is proved. What's probably a mistake goes into a check with a friendly message. If you forget a check like that, somebody is puzzled for an afternoon. If you were to forget the contract, no check would make up for it.

## Her own sheet

There are still brackets and semicolons in it, and a name in quotes. Can't we take the card as it is?

A metaprogram can be given a string. And [as we saw](metas.md#work-it-out-beforehand), it can call the ordinary functions of the program while it's being compiled. So we write a function that reads the card:

<!-- example: sheet.pia -->
```ocaml
let litres = int{0..1000}
let valve = type | Closed | Trickle | Open

(** What goes through the valve before we look again. *)
let spec flow (v : valve) : int = match v with Closed -> 0 | Trickle -> 10 | Open -> 100

(** A rule: under this level, the valve is set like that. *)
let meta below = let (limit) (setting) => [limit; setting]

(** Every limit has to be higher than the one before it. *)
let meta rising = let (rules) =>
  fold (let (last) (rule) =>
    let limit = nth rule 0 in
    if limit > last then limit
    else fail (concat "the rule below " (concat limit " is never used, because a rule before it goes higher"))) 0 rules

(** Writes a function that sets the valve by the first rule that fits. *)
let meta controller = let (n) (rules) =>
  let highest = rising rules in
  let body = fold (let (rest) (rule) =>
    let limit = nth rule 0 in
    let setting = nth rule 1 in
    `( if $!level < $limit then $setting else $rest )) `( Closed ) (reverse rules) in
  `(
    let $n ($!level : litres) : valve
      ensures $!level + flow $!result <= 1000
      ensures $!level < 200 ==> $!result = Open
    = $body
  )

(** A line of the sheet: its number, and the first letter of its word. *)
let line = type { limit : int{0..9999}; word : u8 }

(** How many line ends there are in the text. *)
let line_ends (text : [u8]) : usize
  costs iterations <= len text
= let n : mutable usize = 0 in
  for i in 0..len text
    invariant n <= i && spent iterations = i
  do
    if text.[i] = 10 then n <- n + 1
  done;
  n

(** Reads the line that comes after so many line ends. *)
let read_line (text : [u8]) (after : usize) : line
  costs iterations <= len text
= let seen : mutable usize = 0 in
  let limit : mutable int{0..9999} = 0 in
  let word : mutable u8 = 0 in
  for i in 0..len text
    invariant seen <= i && spent iterations = i
  do
    let c = text.[i] in
    if c = 10 then seen <- seen + 1
    else if seen = after then
      (if c >= 48 && c <= 57 && limit < 1000 then limit <- limit * 10 + (c - 48)
       else if c >= 97 && c <= 122 && word = 0 then word <- c)
  done;
  { limit = limit; word = word }

(** The setting that a word stands for, by its first letter. *)
let meta setting = let (word) =>
  if word = 111 then `( Open )
  else if word = 116 then `( Trickle )
  else if word = 99 then `( Closed )
  else fail "every rule ends in open, trickle or closed"

(** Writes a controller from a sheet of rules. *)
let meta controller_from = let (n) (text) =>
  let rule = let (i) =>
    let l = read_line text (i + 1) in
    below (nth l 0) (setting (nth l 1)) in
  controller n (map rule (range (line_ends text - 1)))

controller_from "decide" R"(
900 open
990 trickle
)"
```

Begin at the end. `R"(` starts a *raw string*, and `)"` ends it. Everything in between is taken as it stands, with its line ends, and there's nothing in it that isn't on the card.

`read_line` is a function like any other. It goes through the text, and when it has seen enough line ends, it picks up the digits of the limit and the first letter of the word. Letters in a text are numbers: 48 to 57 are the digits, 97 to 122 are the small letters, and 10 is the end of a line. Pia runs it while compiling, and for that it wants to know how long it may take, which is what `costs iterations` says. We had that in [In time](cost.md).

Then `controller_from` turns each line into a `below` and hands them all to the `controller` that we have. So nothing that we promised gets lost on the way:

- `950 open` gives the same failed goal, with the same counterexample.
- `990 dribble` gives "every rule ends in open, trickle or closed".
- `900 oops` gives an open valve, because our reader only looks at the first letter.

The last one is sloppy, and you can mend it in an exercise. But see how little it matters. A mistake in `read_line` can give her rules that she didn't ask for. It can't give her rules that overflow the tank, because the proof is about what comes out, and doesn't care how it was read.

## What it does when it runs

Nothing is left of the language in the finished program. There is no table of rules to go through, and no card to read. There's a function with two comparisons, as fast as the one that we typed by hand. You can call it like any other:

<!-- repl: ask.pia -->
```ocaml
let litres = int{0..1000}
let valve = type | Closed | Trickle | Open

(** What goes through the valve before we look again. *)
let spec flow (v : valve) : int = match v with Closed -> 0 | Trickle -> 10 | Open -> 100

(** A rule: under this level, the valve is set like that. *)
let meta below = let (limit) (setting) => [limit; setting]

(** Every limit has to be higher than the one before it. *)
let meta rising = let (rules) =>
  fold (let (last) (rule) =>
    let limit = nth rule 0 in
    if limit > last then limit
    else fail (concat "the rule below " (concat limit " is never used, because a rule before it goes higher"))) 0 rules

(** Writes a function that sets the valve by the first rule that fits. *)
let meta controller = let (n) (rules) =>
  let highest = rising rules in
  let body = fold (let (rest) (rule) =>
    let limit = nth rule 0 in
    let setting = nth rule 1 in
    `( if $!level < $limit then $setting else $rest )) `( Closed ) (reverse rules) in
  `(
    let $n ($!level : litres) : valve
      ensures $!level + flow $!result <= 1000
      ensures $!level < 200 ==> $!result = Open
    = $body
  )

controller "decide"
  [ below 900 Open
  ; below 990 Trickle ]

decide 850
decide 950
```

```console
$ pia repl < ask.pia
...
decide : (level : int{0..1000}) -> valve  (* 2 proved *)
- : valve = { tag = 2 }
- : valve = { tag = 1 }
```

The prompt shows a setting by its number, counted from 0, so that's `Open` and then `Trickle`.

## Larger languages

You've been using languages like this one for a while. `machine`, [in the last chapter](tactics.md), takes a table and gives you a theory. `@derive` [makes functions](derives.md) from the fields of a type. In the tests of the compiler there's [one for multiplying matrices](https://github.com/pia-language/pia-lang/blob/main/tests/codegen/tiled_matmul.pia), which takes the size of a tile and writes the loops for it.

They all work in the same way. There are words that are easy to read, a metaprogram that turns them into ordinary Pia, and a contract that holds whatever the words were.

## Which one to use

- If a function with a few parameters can say it, write a function.
- If people who don't program have to read or write it, or if the same kind of table comes back again and again, make a language.
- Write down three examples of it before you write the metaprogram. Start with words in a list. Take text only when the brackets are really in somebody's way, because then you have to read it yourself.
- Put what must hold in the contract of the code that you generate. Say both halves: what must not happen, and what must.
- Use `fail` for what is probably a mistake, and say it in the words of the language.

## Try it

1. There's a better valve now, with a setting `Half` that lets 50 litres through. Add it. How high can a rule with `Half` go?
2. Once a year the tank is emptied for cleaning, and she adds `below 100 Closed` as the first rule. What does Pia say? Who is right?
3. The tank behind the school holds 400 litres. Give `controller` the size of the tank, and write a card for each of the two.
4. Make `read_line` keep the second letter of the word as well, so that `900 oops` is refused.
