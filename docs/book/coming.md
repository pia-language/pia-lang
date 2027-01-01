# Coming from another language

You know how to program, and you'd like to know what's different here. This page has the surprises, for readers of C++, Rust and OCaml. Python or Java? Read the first section, and then the one about C++.

## For everybody

- **What can go wrong has to be proved, before the program exists.** An index outside an array, a number that doesn't fit, a division by zero: no exception, no panic, no strange value. The compiler says no.
- **Types can be as narrow as you like.** `int{0..1000}` is a type. Put what you know into it, and you'll write fewer contracts.
- **A name means one thing.** You can't use a name again while it's still in use, not even in an inner block. Write `level'` for the next one.
- **Nothing is null, and nothing is thrown.** A function that may have no answer says so in its type, [and so does one that can fail](errors.md).
- **There's no garbage collector.** What needs memory gets it from an allocator, and that can fail too. [Who owns a value](owners.md) is known at every point, so you seldom have to give it back yourself.

## From C++

| You write | In Pia |
| --- | --- |
| `const T&`, `T&`, `T&&` | `borrowed`, `inout`, `moved` |
| a pointer and a size, `std::span<T>` | `[t]`, which knows its `len` |
| `std::optional`, `nullptr` | `option t` |
| `std::variant`, `enum class` | `type \| Closed \| Open of litres` |
| exceptions, `errno` | `result t e`, and `?` to pass the error on |
| destructors | `defer`, and `drop` for a type |
| templates and concepts | [generics](generics.md) and [concepts](concepts.md), proved once |
| macros, `constexpr` | [`let meta`](metas.md) |
| virtual functions | [a `box` over a concept](mixed.md) |

**Small numbers don't grow by themselves.** In C++, two bytes that are added become an `int` first. In Pia they stay bytes:

<!-- example: sum_of.pia -->
<!-- expect: fail -->
```ocaml
let sum_of (a : u8) (b : u8) : u16
= let sum = a + b in
  sum
```

```console
$ piac --verify sum_of.pia
sum_of.pia:2:15: failed: '+' does not overflow u8
  counterexample: a = 255, b = 255, result = 510
0 proved, 1 failed, 0 skipped
```

Say that you want a wider one, and it's added in that:

<!-- example: sum_wide.pia -->
```ocaml
let sum_of (a : u8) (b : u8) : u16
= let sum : u16 = a + b in
  sum
```

**Unsigned subtraction isn't harmless.** `n - k` with a `k` that's too large is a very big number in C++, and a failed goal here. It's the mistake that ports find most often, and there's [a chapter about one](port.md).

**There's no undefined behaviour to remember.** Where the C++ standard says "undefined", Pia has a goal.

## From Rust

You'll feel at home with ownership. A parameter is lent unless you say `moved`, `inout` is like `&mut`, and `?` does what you think.

| You write | In Pia |
| --- | --- |
| `&T`, `&mut T`, `T` | `borrowed`, `inout`, `moved` |
| `enum` | `type \| Closed \| Open of litres` |
| `Result<T, E>`, `?` | `result t e`, `?` |
| `trait` | [a concept](concepts.md), with laws that are proved |
| `dyn Trait` | [a `box` over a concept](mixed.md) |
| `x as u8` | `let y : u8 = x`, which has to be proved |
| `unwrap()` | a `match`, in which you prove that the other case can't be |
| `#[derive(PartialEq)]` | `@derive(eq)` |
| `macro_rules!`, proc macros | [`let meta`](metas.md) |

**What panics in Rust is a goal in Pia.** `xs[i]`, `unwrap` and an overflow don't stop your program one day. They stop you now.

**There are no lifetimes to write.** When a result is lent from a parameter, it says from which: `borrowed(m)`.

**Iterators are often plain loops.** A loop with an invariant says more than a chain of closures, and comes out as the same instructions:

<!-- example: fullest.pia -->
```ocaml
let litres = int{0..1000}

(** The fullest tank, if there is one. Rust: levels.iter().max() *)
let fullest = type | NoTanks | Fullest of litres

let highest (levels : [litres]) : fullest
  ensures (match result with
           | NoTanks -> len levels = 0
           | Fullest h -> forall (i in 0..len levels). levels.[i] <= h)
= if len levels = 0 then NoTanks
  else (
    let h : mutable litres = 0 in
    for i in 0..len levels
      invariant forall (k in 0..i). levels.[k] <= h
    do if levels.[i] > h then h <- levels.[i] done;
    Fullest h)
```

## From OCaml

The code looks like OCaml, and that's the trap.

| You write | In Pia |
| --- | --- |
| `type t = { a : int }` | `let t = type { a : u32 }` |
| `fun x -> x + 1` | `let (x) => x + 1` |
| `xs.(i)` | `xs.[i]` |
| `for i = 0 to n - 1 do` | `for i in 0..n do` |
| `ref`, `:=`, `!` | `let x : mutable u32 = 0`, `x <- 1`, `x` |
| `raise`, `try … with` | `result t e`, `?` and `handle` |
| functors | [generics](generics.md) with concepts |
| `.mli` files | [`interface`](modules.md), in the same file |

**The old name isn't hidden.** In OCaml you'd write this without a thought:

<!-- example: shadow.pia -->
<!-- expect: fail -->
```ocaml
let after (level : int{0..1000}) : int{0..1000}
= let level = level / 2 in
  level
```

```console
$ piac --verify shadow.pia
shadow.pia:2:3: error: 'level' shadows a local of the same name; Pia does not allow shadowing (ADR 0022), so rename it to level'
  = let level = level / 2 in
    ^
```

**Integers have an end.** `int` is the mathematical one, without limits, and only proofs can use it. Code has `u32`, `i64`, or a range. And a function that calls itself has to say why it stops:

<!-- example: sum.pia -->
```ocaml
(** OCaml: let rec sum n = if n = 0 then 0 else n + sum (n - 1) *)
let rec sum (n : int{0..1000}) : u32
  ensures result <= 1000 * n
  decreases n
= if n = 0 then 0 else n + sum (n - 1)
```

**There are no lists, because there's no garbage collector.** Use an array, or [a `vec`](memory.md) when it has to grow.

## Everything else

The [tour](../tour.md) has each feature with an example. If you let Claude help you with a port, the [skills for agents](../agents.md) have a longer table, with Zig and Go in it too.
