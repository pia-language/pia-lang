# 131. A `let` of a function to a type names a family of types; `type` still makes new ones

Date: 2026-12-11

Status: Accepted (2026-12-11, Dean, on two decision cards). Ships in the release being cut now, 0.2.0, for the range DSL showcase ([ADR 0105](0105-ranges-walks-and-set-operators.md)). The design was reviewed as a visual document first: [Pia type aliases with parameters](https://claude.ai/artifact/5mogeTcMG6xh5igKpkCDCo).

## Context

`let byte = u8` names a type, and `let length = type u32` makes a new one ([ADR 0064](0064-distinct-types.md)). A generic type makes a new type for each set of arguments, `let pair = let (t : type) => type { a : t; b : t }` ([ADR 0074](0074-library-types-tensors.md) for value parameters). Nothing named a family of existing types: `let same = let (t : type) => pair t t` was accepted, but `same u8` failed with "only a generic type can take type arguments", and `=> type pair t t` made a distinct type. Issue #1265 has the case that matters: a B+ tree map on the default heaps is about 160 characters, with the region written six times, and every function that takes one spells all of it:

```
Pia.Mem.BtreeMap.btree_map u16 u8 (Pia.Mem.Heap.typed u16 r) (Pia.Mem.Heap.typed u8 r)
  (Pia.Mem.Heap.typed u32 r) (Pia.Mem.Heap.typed usize r) (Pia.Mem.Heap.typed bool r) r
```

Dean chose (2026-12-11) to write the range showcase page with aliases rather than full types.

## Decision

### 1. A `let` of a function to a type is an alias family

A `let` whose value is a lambda of parameters to a type names the type the body names, for each set of arguments:

```ocaml
let on = let (t : type) (r : region) => Pia.Mem.Heap.typed t r
let btree = let (k : type) (v : type) (r : region) =>
  Pia.Mem.BtreeMap.btree_map k v (on k r) (on v r) (on u32 r) (on usize r) (on bool r) r
let log_map = let (r : region) => btree u16 u8 r
```

`log_map r` is the B+ tree type above: nothing new is made, so a value of one passes where the other is asked for, with no conversion. The parameters are what a generic type takes: types (with `where`), regions, and integer values and shapes ([ADR 0074](0074-library-types-tensors.md)). The body is anything `let byte = …` accepts: a type name, a generic type or another alias applied, an array (whose length may be a value parameter, `[u8; n]`), a slice, a range type, an error set. Aliases may use each other in any order.

Only `type` makes a new type, so the rule of [ADR 0064](0064-distinct-types.md) is unchanged and now covers every corner: `let byte = u8` and `let same = let (t : type) => pair t t` name, `let length = type u32` and `let pair = let (t : type) => type { … }` make.

### 2. Two spellings, as functions have

A function is `let f (x : t) = e` or `let f = let (x : t) => e`. A type family is the same: `let log_map (r : region) = btree u16 u8 r` means `let log_map = let (r : region) => btree u16 u8 r`, and a generic type may be written as a function too, `let cell (t : type) = type { v : t }` (Dean, 2026-12-11, decision card). An interface lists either spelling. A `let` written as a function is a type family only when every parameter is a type, region or integer value, it has no result type or contracts, and its body names a type, so no function changes meaning: a function's body is a value, and `let id (n : usize) = n` stays a function.

### 3. Aliases are unfolded by the type checker, and deduction looks through them

The expander (`nameFamily` in `src/meta/Expand.cpp`) turns an alias family into the generic type item whose body is its type marked `alias`, as `nameAliases` does for `let byte = u8`. The type checker's `instantiate` resolves `log_map r` to the type its body names and records no instance of `log_map`, so instances, contracts, the prover and codegen see only that type, and an alias costs no goal, no sort and no code. Deduction (`TypeResolver::unify`) unfolds `log_map r` into its body before matching it, so `(m : borrowed log_map r)` deduces `r` from a `btree_map …` argument. Arity and kind are checked at the use, as for a generic type: `same` alone, `same u8 u8` and a type where a region goes are errors at the use that name the alias.

An interface lists an alias by its definition, as it lists a type, and the importer resolves `Sensors.log_map r` the same way, so an interface's hash covers what the alias stands for.

### 4. Messages print the type the alias stands for

Messages, hover and the REPL's `:type` print the full type, as for `let byte = u8` today (Dean, 2026-12-11, decision card). Printing the alias as written beside it, `log_map r`, needs the type checker to carry where a type came from, and comes in the next minor release (#1273).

### 5. What an alias is not

- **Not recursive.** `let loop = let (t : type) => pair t (loop t)` is an error that says to write `type` for a recursive type ([ADR 0047](0047-recursive-sum-types-and-shared-references.md)).
- **Not partially applied.** `let m16 = btree u16` stays an error; an alias is used with all its arguments, and a shorter family is written with its own parameters.
- **Not a type-level metaprogram.** An alias has no `match` or computation; computing a type stays [ADR 0035](0035-substitution-failure-and-total-constraints.md)'s.
- **Not a new keyword.** No `alias`, `using` or `typedef`; nothing accepted before changes meaning, so no migration rule.

## Checklist

- **Strongest guarantee by default.** An alias is its type, checked and proved as that type; nothing is relaxed.
- **No version numbers in plans.** Ships in 0.2.0, the release being cut; the message change is "the next minor release".
- **Deferred steps.** (a) Messages printing the alias as written (#1273): without it, messages print the full type, which is exact, only longer. (b) A generic distinct type over region or value parameters, `type log_map r`, stays an error as before: a distinct type's conversion needs equality over its contents, which records holding slices do not have yet, and a generic distinct type has no unwrapping call. Neither leaves an alias weaker than its name.
- **No workarounds in public APIs.** This removes one: library and showcase signatures name `log_map r` instead of a spelled-out type.
- **Benchmarks.** None.

## Consequences

- Library and user code can name container types once, with their allocators, and the range showcase page reads at the level of its idea.
- An alias and its type are interchangeable everywhere, including across modules, at no cost.
- Long types still appear in messages until #1273.
