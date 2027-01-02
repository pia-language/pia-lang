---
name: pia-contracts
description: Write Pia contracts that prove - requires, ensures, old, quantifiers, loop invariants, decreases measures, spec functions and lemmas - and turn each kind of failed goal into the right fix. Use when writing or repairing Pia code whose goals fail or are skipped.
---

# Writing contracts and loop invariants

The verifier proves each function on its own, from its own contracts and the *contracts* of what it calls. So a contract is an interface: `requires` is what every caller must prove and the body may assume, and `ensures` is what the body must prove and every caller may assume. The reference is the Contracts section of [docs/tour.md](../../docs/tour.md#contracts) and [docs/verifier.md](../../docs/verifier.md).

| Clause | Meaning |
| --- | --- |
| `requires p` | precondition |
| `ensures p` | postcondition; `result` is the returned value |
| `old e` | in an `ensures`, `e` as it was on entry |
| `moved s.[i]` | the element in slot `i` of a buffer of `@linear` elements (or ones with a drop) was moved out; a value read needs it false, a store needs it true. A generic that says it is proved once for every instance. A `cast` view, and a fresh lease from an allocator's `take`, start with every slot moved; an `unsafe view`'s slots are unknown, so a trusted module says `assume moved w.[0] = false` before it takes a value out, which then meets its type's `where`, and `assume moved w.[0]` before it stores one |
| `tells e` | what the function lets out of a `@secret` value, after the other clauses and with the body's `=` on its own line; without it, nothing. `tells [e for i < n]` is a buffer, element by element (`docs/hardware-attacks.md`) |
| `forall (i in lo..hi). p`, `exists (i in lo..hi). p` | bounded quantifiers |
| `assert p`, `assume p` | proved here; assumed here without proof (avoid `assume`; it needs a `@trusted` file) |
| `invariant p` | on a loop: holds on entry and after every iteration |
| `decreases m` | on a `while` loop or a recursive function: never negative, and goes down |

Arithmetic *inside* a contract is exact mathematics, so `ensures result = a + b` cannot overflow. Arithmetic in code is checked. A shift or rotation in a contract has a known value only where its amount is in range (`0 <= n`, and at most the operand's width unless `n` is a literal or the shift is `>>`), so bound `n` in a `requires` before you claim anything of `a << n`.

## Start bare, let the goals tell you

Write the body with no contracts, run it (`piac --verify`, or a REPL cell), and fix one failed goal at a time. For each failure, choose:

| The failure says | If | Then |
| --- | --- | --- |
| `'+' does not overflow T` | callers never pass such values | `requires` that bounds the inputs |
| | it can happen | change the body: a wider result type, saturating `+|`, a guard, or compare by subtraction (`n - pos < 2` rather than `pos + 2 > n`) |
| `the index is within bounds` | the length is the caller's business | `requires len xs >= ...` |
| `the element is in its slot` / `the slot it fills was moved out of` | a linear element's slot is the caller's business | `requires moved s.[i] = false` (before a read) or `requires moved s.[i]` (before a store), and an `ensures` of what the function leaves |
| | | otherwise guard the access with an `if` |
| any goal about a buffer after a call of `f` | `f` takes it `mutable` and is in another module, or writes it | say in `f`'s contract what it leaves: `ensures xs = old xs` if it writes nothing |
| `the precondition of 'f' holds` | | prove it at the call: a guard, a `requires` on this function, or an `ensures` on whatever produced the argument |
| `'f' tells no more than this function's 'tells'`, `what 'f' tells is the same whatever the secrets are` | the counterexample's two runs tell what nobody should learn | reveal less: compute the answer from the secrets, then reveal that alone |
| | the function may say so | add it to `tells` |
| | the value is the one the clause names, but came from a loop or a call | say what it is in the loop's invariant or the callee's `ensures`: each run knows only those |
| `the postcondition holds` | the claim is wrong | weaken the `ensures` |
| | the claim is right but not derivable | the body lost information: add a loop invariant, or an `ensures` on a callee |
| `'f' keeps the invariant of 's'` | `f` changes the state `s`, or another that its invariant names, and does not set the rest to match | change them together, or ask for what is missing with a `requires` |
| `the loop terminates` / `the recursion terminates` (skipped) | | add `decreases` |
| `case k: some result can meet the ensures of 'f'`, with `hint: specification failure` | a case that `Pia.Test.Gen`'s `cases f` wrote (ADR 0056) | the contract is wrong, not the code: no value of the result type satisfies it at the counterexample's inputs (`ensures result = a + b` on a `u8` result at 255, 255). Correct the `ensures`, widen the result type, or add a `requires` that rules the inputs out |
| `case k: 'f' meets its ensures` | | the call breaks `f`'s contract at the counterexample's inputs: fix `f` |
| `the model 'm' gives the sort 'T.s' a type with a value` | `[no value meets the type's refinements and invariant]` | the sort's type is empty, so the model would meet any axioms: fix the type's `where` (ADR 0102) |
| | the solver gave up | name a value: `let sort s = t @witness(e)` |
| `the axiom 'T.a' can apply in the model 'm'` | `[its requires never holds: ...]` | the axiom says nothing: fix its `requires` (often `>` for `<`), delete it, or give the model a value it speaks of (ADR 0102) |
| `the theory 'T' tells the values of its sorts apart` | `[trivial_model: its axioms hold when each sort has one value ...]` | the theory cannot say that two values differ: add an axiom that does (`size empty = 0`, `size (push s v) = size s + 1`), or, when it is weak on purpose, `let theory T @allow(trivial_model) = sig` (ADR 0102) |
| `the claim of 'x' does not follow from the axioms` (a `@refutable` lemma) | `[it follows from them]`, or no counter-model found | the theory says too much, so weaken an axiom, or drop `@refutable` if the claim is meant to hold; if none was found, give the theory a model where the claim is false (ADR 0102) |
| `'put' implements 'Stack.push'` | the counterexample is in the theory's model | the function does not do what the theory's does, as `view` reads its record: fix the code, or the spec-only field it sets (`abs = Stack.push t.abs v`). For `result t e` only `Ok` is asked (ADR 0102) |
| | no counterexample, or `gave up` | the function's result is not tied to the abstract value: state it in the record's invariant (`where int n = Stack.size abs`), or require it |

A `requires` that only restates the failure (`requires x < 255` for `x + 1`) is right when the caller really owns that fact. If no caller can meet it, it has only moved the bug. Check callers by proving them too.

## Loop invariants

The verifier never unrolls a loop. It checks the invariant on entry, then walks **one arbitrary iteration** in which the loop variable and every value the loop changes are fresh, and only the invariant is known about them. After the loop, again only the invariant (and, for a `for`, that the loop variable reached its bound) is known.

So an invariant has to say everything the body and the code after the loop need about the changing values. Without one, an accumulator is unknown and its update can overflow:

<!-- example: total_bare.pia -->
<!-- expect: fail -->
```ocaml
let total (xs : [u8]) : u32
  requires len xs <= 1000
= let s : mutable u32 = 0 in
  for i in 0 .. len xs do s <- s + xs.[i] done;
  s
```

```console
$ piac --verify total_bare.pia
total_bare.pia:4:36: proved: the index is within bounds [presburger]
total_bare.pia:4:34: failed: '+' does not overflow u32
  counterexample: len xs = 1, result = 4294967550
1 proved, 1 failed, 0 skipped
```

Bound the accumulator by the loop variable. The same fact then gives the postcondition after the loop:

<!-- example: total.pia -->
```ocaml
let total (xs : [u8]) : u32
  requires len xs <= 1000
  ensures result <= 255000
= let s : mutable u32 = 0 in
  for i in 0 .. len xs
    invariant s <= 255 * i
  do s <- s + xs.[i] done;
  s
```

```console
$ piac --verify total.pia
total.pia:6:5: proved: the loop invariant holds on entry [presburger]
total.pia:7:15: proved: the index is within bounds [presburger]
total.pia:7:13: proved: '+' does not overflow u32 [presburger]
total.pia:6:5: proved: the loop invariant holds after each iteration [presburger]
total.pia:3:3: proved: the postcondition holds [smt]
5 proved, 0 failed, 0 skipped
total.pia:3:3: warning: this postcondition only bounds the result by constants; say it in the type instead, the return type int{0..255000}, so the fact travels with the value and intervals can use it [range_ensures]
    ensures result <= 255000
    ^
  fix: Move the bound into the type: the return type int{0..255000}
```

The warning is a lint (docs/idioms.md): a constant bound on the result says what the return type `int{0..255000}` would, and the type carries the fact to callers for free.

Patterns that come up again and again:

- **Accumulators:** `s <= max_step * i`, or `s = spec_sum xs i` with a spec function (below) when callers need the exact value.
- **Index ranges in `while` loops:** `i <= len xs`, so that `xs.[i]` behind `i < len xs` is in bounds and the code after the loop knows `i <= len xs`.
- **What has been written:** `forall (k in 0..i). dst.[k] = src.[k]`, so that the `ensures` can say the whole buffer was copied.
- **What has not changed:** a value the loop does not write needs no invariant, but a buffer the loop writes is fresh after the loop: state what stays the same about it.

## Termination

A `for` loop always ends. A `while` loop needs `decreases`:

<!-- example: find.pia -->
```ocaml
let find (xs : [i32]) (x : i32) : usize
  ensures result <= len xs
= let i : mutable usize = 0 in
  while i < len xs && xs.[i] <> x
    invariant i <= len xs
    decreases len xs - i
  do i <- i + 1 done;
  i
```

The measure is checked at the end of each iteration: never negative, and smaller than before. A recursive function takes `decreases` on its header, checked at each recursive call.

Functions that call each other (a cycle, such as `is_even` and `is_odd`) each need `decreases`, and every call within the cycle must land on a smaller measure: "the measure of 'g' at the call is below the measure of 'f'". Without one, each call in the cycle is skipped as "'f' and 'g' call each other". This matters most for lemmas: two lemmas that call each other would otherwise prove anything.

## `old`, quantifiers and spec functions

`old e` names a value on entry, for functions that change a buffer:

<!-- example: swap.pia -->
```ocaml
let swap (xs : borrowed inout mutable [u8; 2]) : unit
  ensures xs.[0] = old (xs.[1]) && xs.[1] = old (xs.[0])
= let t = xs.[0] in xs.[0] <- xs.[1]; xs.[1] <- t
```

A **spec function** (`let spec`) is pure, total and erased by codegen. It is the way to name a property in contracts: to the solver it is a function with its `ensures` and one unfolding of its body. A **lemma** (`let lemma`, returns `unit`) is proved once, and a call to it adds its `ensures` as a fact; a recursive lemma with `decreases` is a proof by induction. `@fuel(n)` on a spec function's return type unfolds it `n` levels. See [docs/verifier.md](../../docs/verifier.md#spec-functions-and-lemmas).

**Opaque spec functions** (ADR 0063). A spec over a whole stream or table, put in a loop's context, makes every goal of the loop slow, even ones that never needed it. Mark it `@opaque`: calls keep its range and `ensures`, but not its definition. Reveal it with `with f` after the contracts of the small lemma that needs it, or with `with f in e` for one expression. A failed goal's hint says when an unrevealed opaque function may be the reason.

**Spec state** (`let spec`, ADR 0058) is a fixed array that code writes and only specification reads, for a proof that needs state that evolves with the loop: a reference implementation run beside the real one, or a trace of what was written. Invariants relate the code's state to it. A spec parameter, `(spec log : inout [u16; 64])`, shares it with a callee. See [docs/verifier.md](../../docs/verifier.md#spec-state).

<!-- example: trace.pia -->
```ocaml
let copy_trace (src : [u8; 8]) (dst : out [u8]) : unit
  requires len dst = 8
  ensures forall (k in 0 .. 8). dst.[k] = src.[k]
= let spec seen : mutable [u8; 8] = zeros in
  for i in 0 .. 8
    invariant forall (k in 0 .. i). seen.[k] = src.[k] && dst.[k] = seen.[k]
  do
    dst.[i] <- src.[i];
    seen.[i] <- src.[i]
  done
```

**A whole-stream theorem** ("the decoder's output is what the format's reading of the input gives") goes in this shape, which `lib/Pia/Image/Gif/Lzw.pia`'s `decode_ref` and `lib/Pia/Compress/Huffman.pia`'s `decode` use:

- **Write the reading as a trace spec.** Its spec parameters hold what each step read and wrote (positions, codes, output offsets). Make it a recursion over the steps (`lzw_from j`), not `forall j. step j`, because a quantified step in a loop's context swamps every goal of the loop.
- **Make the big specs `@opaque`.** Reveal them only in one small lemma per kind of step, and state those lemmas' facts with explicit indices, one array cell per fact. Two foralls that have to match each other's terms are what time out.
- **Take the theorem as a guard.** The function takes the reading as spec parameters and a `spec h : bool`, requires `h ==> reading_ok ...`, and ensures `h ==> result = ...`. The plain entry point calls it with `h = false` and any spec arrays, so codegen erases the extra parameters and there is one copy of the code.

## Pitfalls

- **Calls to ordinary functions or constants inside contracts are unknown values.** `requires a < limit`, where `limit` is a `let` constant, does not give the solver `limit`'s value. Write the literal, or use a spec function.
- **A call in a callee's `ensures` is unconstrained at the caller.** If callers need what it means, express it with a spec function.
- **No shadowing.** A `let` inside a body cannot reuse any name in scope, including a parameter's.
- **Narrow operands shift at their own width.** `buf.[i] << 8` on a `u8` fails `the shift amount is less than 8`. C promotes before shifting, Pia does not. Widening is implicit, so bind the operand to a wider `let` first (`let hi : usize = buf.[i] in hi << 8`), or write the shift first under a wide annotation, as in `let size : usize = (buf.[i + 1] << 8) | buf.[i]`.
- **Wrap and saturate only on purpose.** `+|` saturates; overflow behaviour is otherwise a goal, not a silent wrap.
- **Quantify over the index itself.** Write `forall (q in off .. off + n). acc.[q] = f (q - off)`, not `forall (l in 0 .. n). acc.[off + l] = f l`. The solver uses a quantified fact by matching `acc.[q]` against a term of the goal, and simplifies `off + l` before it can match it, so the second form proves slowly or not at all once `off` differs between two facts (`tests/codegen/tiled_matmul_simd.pia`: 57 s against 30 ms). Put a step that turns one form into the other in a lemma of its own.
- **Say a float cell is unchanged by its bits: `to_bits x = to_bits y`, or `identical x y`.** Float `=` is IEEE's, so it loses the sign of a zero and fails on a NaN, and an opaque predicate does not cross it. In a generic's contract `=` on a `t` already means one value, so at `f32` it gives you `to_bits` equality (`tests/verify/generic_equality.pia`). A call of `identical` or of a spec function inside a quantifier means what its contract or definition says at every element, whatever the quantifier binds (`forall (i in 0 .. m) (j in 0 .. n). identical c1.[at i j m n] c0.[at i j m n]` carries a predicate from `c0` to `c1`; `tests/verify/quantified_defs.pia`).
- **Keep float facts and real arithmetic in separate goals.** Turn `finite` and an operation's contract into facts over `to_real` in one small lemma, and do the algebra in lemmas whose parameters are all `real`. One goal holding both can run for minutes.
- **Prove a cost bound path by path, and never read `spent` outside loop invariants.** Any `spent` read in a function, even an `assert` or a lemma argument, turns off the verifier's `sadd` reading of its counter, and its cost goals get dearer. Instead call one lemma per path whose `ensures` is `counter-in-call-order <= bound`, with the callees' bounds as arguments, as `la_path` in `lib/Pia/Mem/BtreeNodeInsert.pia` does (ADR 0136, docs/verifier.md, "Proving a bound path by path"). In a loop whose invariant already reads `spent`, keep the count from the start of a step, `let spec s0 : usize = spent calls`, and call one step lemma after the step's call with `s0` and `spent calls`, rather than a lemma before the call that must bound a charge it cannot see yet (`seek_call` in `lib/Pia/Mem/BtreeNodes.pia`, `tests/verify/spec_local_spent.pia`, ADR 0062 amendment 2026-12-26).
- **`assume` is a hole in the proof.** It is an error outside a file marked `@trusted`. Prefer `requires`, which moves the obligation to callers, where it is proved.
