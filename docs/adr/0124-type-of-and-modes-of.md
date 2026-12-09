# 124. `type of e` names the type an expression already has, `modes of e` its binding's modifiers, `contract of f` a function's contract and `shape of f` its bare arrow; none runs its operand

Date: 2026-12-10

Status: Accepted (2026-12-10, Dean, with his answers below). Planned for the next minor release. The design was reviewed as a visual document first: [Pia type of operator](https://claude.ai/artifact/F1BeTc2GjcCHzsSytxWNAx).

## Context

Dean asked (2026-12-10) for a "type of" operator, to name the type of an expression or binding where a type is needed. Pia has none. Types are values ([ADR 0002](0002-single-let-binding-form.md), [ADR 0064](0064-distinct-types.md)), so a `let` can name a type that is written out, but not one that is only known from an expression. Four cases show the gap:

1. **Long types.** A map from [library.md](../library.md) is a `flat_hash_map u16 u8 (Pia.Mem.Heap.typed u16 r) (Pia.Mem.Heap.typed u8 r) (Pia.Mem.Heap.typed u8 r)`. A second map of the same type has to spell all of it again.
2. **Types that follow their source.** A parameter that should have the type of another module's record field repeats the field's type and goes stale when it changes.
3. **Types that cannot be written.** A lambda with captures has a closure type of its own, `lambda@f.pia:12:9` ([ADR 0044](0044-function-values-and-lambdas.md)). Nothing can name it, so it cannot go in an `option` or a second binding.
4. **Deduced locals.** `let x : mutable = e` (#453, Dean 2026-12-09) deduces a mutable local's type. It is one instance of the general need.

The REPL's `:type e` already computes the type a `let` would give `e` (`sema::typeName` in `src/repl/Session.cpp`), and drops binding modifiers: `:type m` for `let m : mutable u8 = 1` prints `u8`.

## Decision

### 1. The form: `type of e`

`type of e` is the static type of `e`. `type` and `of` are both reserved, and `of` never starts a type, so the form is unambiguous and adds no word (Dean, 2026-12-10, on a decision card, after asking whether `type` could do the query as well as the definition). [ADR 0064](0064-distinct-types.md)'s rule becomes: `type` without `of` always makes a new type, and `type of` names one that exists. They compose: `type (type of l)` is a new distinct type over whatever `l` has.

Bare `type x` on a value is an error that says to write `type of x`, so the meaning of `type` never depends on whether a name is a type or a value. As for any type application, an argument beyond a name, a field path or a literal goes in parentheses: `type of (xs.[0])`, `type of (f a)`.

Rejected: `typeof e` as a prelude name (a new name, and a migration rule for programs that define their own), and `typeof` as a reserved keyword (a new keyword).

### 2. What it gives

`type of e` is exactly the type `let v = e` would give `v`, and the type `:type e` prints:

| Expression | Declared as | `type of` gives |
| --- | --- | --- |
| `x` | `let x = 5` | `i32`, as for `let` |
| `a + a` | `let a : u8 = 3` | `u8`: arithmetic stays in its type, and overflow is a goal |
| `c + c` | `let c : int{0..9} = 4` | `int{0..9}` |
| `(a, a)` | | `(u8, u8)`; result names such as `(q : u32, r : u32)` are not part of the type |
| `l` | `let l = length 5` | `length`, never `u32` |
| `g a` | `let g (y : u8) : u8 ...` | `u8`, the result of the overload the call picks |
| `below` | a lambda with captures | its closure type |
| `u8` | | `type` |
| `insert m k v ?` | | the success type after `?` |

Facts the prover knows never narrow it: a `u8` proved below 10 is still `u8`. A refinement written in the type stays, since it is part of the type.

### 3. Where it may appear

Anywhere a type is written: an annotation, a parameter, a result type, a type argument (`f<type of x>`), a `where` predicate, a concept constraint (`where Eq (type of k)`), a record field, a contract (`requires n <= max (type of c.sent) - c.sent`, with ADR 0059's `max`), and an argument to a type-level metaprogram (`widen (type of a)`, `element (type of xs)`, `size_of (type of r)`), which receives the resolved type.

In a signature, a parameter's type may name the parameters before it, as `[u8; n]` already does, and the result type may name all of them. A name later in the list is an error that says so. A result type that depends on itself through `type of`, as in `let f (x : u8) : type of (f x)`, is an error.

In a generic definition, `type of` of anything whose type is a parameter `t` is `t`, so the definition is still proved once ([ADR 0043](0043-generic-definitions-proved-once.md), #731). Each instance resolves it again with `t` bound.

`let x : mutable = e` (#453) means `let x : mutable (type of e) = e`.

### 4. `e` is checked, never run

`e` must type check and its overloads must resolve, so a mistake in it is still an error. Otherwise it has no effect, as C's `sizeof` has none:

- **No code.** `type of (read_all fd ?)` reads nothing and adds no error path.
- **No goals.** `type of (xs.[i])` raises no bounds goal, and `type of (a + b)` no overflow goal.
- **No moves or borrows.** `type of (take m k)` leaves `m` whole and lends nothing.
- **No run-time type.** A `box c` gives `box c`, never the type inside it. Pia keeps no type at run time.

An overloaded name with no arguments is an error that lists the candidates and says to apply it or name one, `put<u8>`. A generic function's name with no type arguments is an error that says to give them.

### 5. Modifiers are dropped, and `modes of e` gives them back

`mutable`, `inout`, `borrowed` and `moved` describe a binding, not its value ([ADR 0005](0005-parameter-modifiers.md)), so `type of` drops them: `type of m` is `u8` for `let m : mutable u8` (Dean, 2026-12-10, decision card). `mutable (type of m)` adds one back.

Dean asked (2026-12-10) for a way to query the modifiers, since metaprograms need them. `modes of e` gives the other half of the annotation as a prelude value:

```ocaml
let modes = { own : Owned | Borrowed of lender | Moved;
              access : In | Out | Inout;
              change : Fixed | Mutable }
```

A type-level metaprogram or a `where` predicate matches on it, as in `where writable (modes of s)`. A `borrowed(m)` brings its lender. In an annotation, a modes value may come before a type, so `let y : (modes of x) (type of x) = x` copies a whole binding, which stays explicit and opt-in. `modes` is a keyword only right before `of`, as `step` and `costs` are contextual, so it adds no reserved word. A value with no binding, such as `a + b`, has `{ own = Owned; access = In; change = Fixed }`.

Expansion-time metaprograms already read modifiers as written, through `param_types` and the other builtins in [meta.md](../meta.md); `modes of` answers for resolved bindings: locals, field paths and deduced results.

### 6. A function's type keeps its contract

Recommended, by [ADR 0004](0004-strongest-guarantee-by-default.md): `type of step`, for `let step (x : u8) : u8 requires x < 255 ensures result > x`, is the arrow with its contract, `(x : u8) -> u8 requires x < 255 ensures result > x`, so a parameter `(f : type of step)` takes only functions that meet it. The bare arrow is the explicit relaxation, through `shape of step`. Dean accepted this with the ADR (2026-12-10); the bare arrow by default was rejected.

### 6a. `contract of f` gives a contract on its own, and `shape of f` the bare arrow

Dean asked (2026-12-10) whether contracts can be queried apart from types, and whether they mean anything alone. They do: a precondition is a predicate over the inputs, and a postcondition a relation between the inputs and the result (with `old`, between two states), which is what spec functions already state. `contract of f` is that pair over `f`'s parameter list, with its cost (`costs`) and frame (`reads`) clauses, and the names of any module state it reads. It completes the split: `type of f` is the arrow with its contract, `shape of f` the bare arrow (its parameter and result types, no contract; for a value that is not a function, `shape of x` is `type of x`), and `contract of f` the predicates.

- **Reuse:** `(g : (x : u8) -> u8 with contract of step)` gives an arrow `step`'s contract, by name.
- **Refinement:** `refines (contract of g) (contract of f)`, in a `where` or a lemma, is the goal [ADR 0077](0077-definitions-inherit-interface-contracts.md) and [ADR 0107](0107-relaxing-a-callee-to-its-callers-contract.md) already check, a weaker `requires` and a stronger `ensures`, stated directly.
- **Guards and tests:** `(contract of step).requires x` is the precondition as a spec predicate.

Expansion-time metaprograms keep reading contracts as syntax through `hypotheses` and `conclusion`; `contract of` is the resolved, typed form. `contract` is a keyword only before `of`.

### 7. Metaprograms

Expansion-time metaprograms run before types exist, so they cannot ask for one. They write `type of` into the code they make, and the type checker answers where the code lands; hygiene ([ADR 0022](0022-metaprogram-hygiene.md)) renames quote binders as usual:

```ocaml
let meta swap_through (a : syntax) (b : syntax) : syntax =
  `( let tmp : type of $(a) = $(a) in
     $(a) <- $(b);
     $(b) <- tmp )
```

Type-level metaprograms run while types are checked and receive `type of` and `modes of` already resolved. No new meta builtin is needed.

### 8. Interfaces, the REPL and the language server

An interface (`.piai`) stores the resolved type, so an importer never re-runs the expression and needs no name it uses. `:type e` in the REPL and hover in `pia-lsp` call the same resolver, so the three agree by construction.

## How it is built

Sema's type resolution meets `type of e` and asks IRGen for `e`'s type: IRGen generates `e` in the current scope inside a function it then erases, with its goals and ops, as it already does to infer an untyped lambda's result type ([irgen.md](../irgen.md), step 4 of ADR 0044). It reads the type of the value, drops binding modifiers, and keeps an arrow's contract. `modes of e` reads the binding's modifiers from the same scope. The parser adds `type of` and `modes of` as type atoms.

## Checklist ([README](README.md))

- **Strongest guarantee by default.** `type of` never weakens a type: facts are not added, refinements and contracts are kept (section 6), and copying a binding's modifiers is explicit.
- **No version numbers.** Planned for the next minor release; not part of the 0.2.0 cut.
- **Deferred steps.** None. Every step below ships together.
- **No workarounds in public APIs.** None: it is a core form, not a library stand-in.
- **Benchmarks.** None promised.

## Consequences

- One rule for every expression, unlike C++'s `decltype(x)` and `decltype((x))`.
- Long and unwritable types are named once, and types follow their source.
- `type` gains a second form, so the tour and the grammar teach both side by side.
- No migration: no source that parsed before means anything new (`no-migration: type of and modes of were errors before`).

## Steps

Tracked by [#1175](https://github.com/pia-language/pia-lang/issues/1175), labelled `release: next`.

1. Parse `type of e` and `modes of e`; resolve `type of` in Sema through IRGen's throwaway generation; signatures, generics, cycles and the errors in section 4. Tests: `tests/verify/type_of.pia`, `tests/irgen/type_of_errors.pia`.
2. `modes of`, the prelude `modes` record, and a modes value before a type in an annotation; `contract of`, `shape of`, `with contract of` on an arrow, and `refines`. Tests: `tests/verify/modes_of.pia`, `tests/verify/contract_of.pia`.
3. Interfaces store resolved types; `:type` and hover share the resolver. Tests: `tests/modules/type_of.pia`, a REPL session test.
4. Docs and skills: the tour's types section, `grammar.md`, `meta.md`, `features.md`; `pia-language`'s syntax table and `pia-porting`'s map (C23 `typeof`, C++ `decltype`, Zig `@TypeOf`).
