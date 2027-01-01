---
name: pia-idioms
description: Act on Pia's lint warnings (range_requires, generic_candidate, nonlinear_contract, costly_goal and the rest) and shape code so its proofs stay cheap - which rewrite each lint wants, when to keep the original with @allow, and how to split costly goals. Use when piac or pia-lsp prints a `warning: ... [name]`, when reviewing Pia for idiom, or when a proof is slow.
---

# Pia idioms and lints

Idiomatic Pia states each fact as early as it can be said: in a type, then a contract, then a spec function or lemma, then a generic or metaprogram, then an `assert`, and an escape hatch last ([ADR 0037](../../docs/adr/0037-idiomatic-pia-and-lints.md)). The earlier rungs are also the cheaper proofs, so following the lints makes a file prove faster. `pia-language` has the ladder with examples; [docs/idioms.md](../../docs/idioms.md) has the measurements behind it.

Lints are opinions, never errors. They print to stderr as `file:line:col: warning: ... [name]`, often with a `fix:` line that `pia-lsp` offers as a quick fix. They run on the program as written, before metaprograms expand it, in `piac --check`, `--verify` and every `--emit` mode.

## What each lint wants

| Lint | You wrote | Rewrite to | Keep it when |
| --- | --- | --- | --- |
| `range_requires` | `requires x <= 100`, or `forall k. xs.[k] < 16` | `(x : int{0..100})`, `(xs : [int{0..15}])` | the bound mirrors a C signature that must not change size |
| `range_ensures` | `ensures result < 16` | a return type `int{0..15}` | the result's C type is fixed |
| `redundant_bound` | `requires x >= 0` on a `u8` | delete it | never |
| `generic_candidate` | the same body at `u8` and `u16` | one function `(t : type where C t)` | the copies are meant to diverge |
| `metaprogram_candidate` | bodies that differ only in constants | range-typed parameters, or a `let meta` that generates them | the constants are a public table |
| `duplicate_function` | an exact copy | a call | never |
| `derivable_eq` | a field-by-field equality | `@derive(eq)` on the type | the equality is deliberately partial |
| `nonlinear_contract` | `requires w * h <= n`, or `/ n` in a contract | range-typed factors, a helper with `@overflow(saturate)` and a linear contract, or a lemma | rarely: every goal in the function pays for it |
| `discarding_property` | `piac --test`: a `G.check` property whose `requires` refuses over nine drawn rows in ten | the bound in the parameter's type, or `G.using "p" gen` with a generator that meets it | no `@allow`: it is about the test, not the code |
| `walk_misses` | `piac --test`: an operation of `G.walk` that no run called | an operation that reaches the state it needs, longer walks (`G.max_size`), or a weaker `requires` | no `@allow`: it is about the test, not the code |
| `deep_fuel` | `@fuel(n)` above 4 | a lemma proved by induction with `decreases` | n is 5 or 6 and the spec is tiny |
| `assume` | `assume p` | `requires p` if callers can promise it, `assert p` or a lemma if it follows | a `@trusted` file stating a platform fact |
| `costly_goal` | a goal costing 10% or more of the solver limit, or for which Z3 made 20,000,000 clauses or more (a division or remainder it bit-blasts under a quantifier, which the cost does not count) | split it (below); for clauses, state the fact without the division, such as a shift and a mask by a power of two | never; raise `--costly-goal` or `--costly-clauses` only to silence a known one in CI |
| `needless_rec` | `let rec` on a type that is not recursive | `let` | never |
| `box_dispatch` | `area b` on a `box Shape` nothing says the type of | `requires is<square> b`, `if is<square> b then area b else ...`, or a generic `(t : type where Shape t)` when the types are known when compiling | the code must be polymorphic at run time (a UI toolkit): `@allow(box_dispatch)` |
| `repeated_contract` | a definition repeats its interface's contract exactly (parameter names aside) | delete the definition's `requires`/`ensures`/`costs`/`reads`; it takes the interface's (ADR 0077) | never; a stronger contract is not flagged |
| `double_probe` | `if contains m k then m.[k] <- v else insert m k v ?`: the map is searched twice for one key | `let e = entry m k ? in (if e.found then e <- e + 1 else e <- 1)` to write or insert; `consume m k` to remove; `find m k` to read (ADR 0103) | the container's own implementation, such as `consume` built from `contains` and `take` |
| `derived_mark` | going on with what was lent to `M.f`, whose parameter borrows from `program`, where only piac's `@derived(stores())` says that `f` does not keep it | `@stores()` after `f`'s type in `M`'s interface, if you own `M` and mean it to stay so | the other module is not yours, and a refused build after an upgrade is acceptable: `@allow(derived_mark)` |
| `needless_assert` | `assert writable a` before anything was given `a` | delete it; keep one after a call that may have kept `a` | it states what the reader should know: `@allow(needless_assert)` |
| `needless_loan` | `unsafe loan a` where nothing else may hold `a`, as the function proves with `a` itself | `a`, after `assert writable a` if the lint says so | someone whom piac does not see writes it, such as a C function or a device: `@allow(needless_loan)` |
| `redundant_call` | `drain ()` where `line` is known to be empty: the postcondition says what each state it may change is, and each is that already | delete the call | it states what the reader should know, or the state is about to get another writer: `@allow(redundant_call)` on the function |
| `unsafe_hazard` | `unsafe view at 1` where `at` is a plain number: nothing says that the memory is there, aligned and lent to this function (ADR 0148) | `requires unsafe lent at 8 && at % 8 = 0` where a caller can show it, else `assume unsafe lent at 8 && at % 8 = 0` in front of the view, which is then checked against it; or `unsafe view (unsafe pointer b + k) n` where the memory is a buffer's | the memory is C's or was read from memory and there is nothing to state: `@allow(unsafe_hazard) unsafe view at 1`, on that view alone. A view piac shows to be wrong (address 0, misaligned, past the last address) stays an error |

To keep a form deliberately, put `@allow(name)` on the function's return annotation, with a comment saying why:

<!-- example: narrow.pia -->
```ocaml
let narrow (x : u32) : u8 @allow(range_requires)
  requires x < 256   \ kept as a contract: it mirrors the C API
= x
```

`piac --no-lint=name` turns one off for a run and `--no-lint` turns them all off, which is for tests that check output, not for silencing advice.

A `warning: ... [deprecated]` is not a lint: it names a migration rule, and the old form it flags stops compiling in the next release. Apply its quick fix, or run `piac migrate` on the file ([docs/migrations.md](../../docs/migrations.md)); no flag turns it off.

## The lint in practice

<!-- example: percent.pia -->
```ocaml
let scale (p : u8) : u16
  requires p <= 100
= p * 3
```

```console
$ piac --check percent.pia
percent.pia:2:3: warning: this precondition only bounds 'p' by constants; say it in the type instead, (p : int{0..100}), so the fact travels with the value and intervals can use it [range_requires]
    requires p <= 100
    ^
  fix: Move the bound into the type: (p : int{0..100})
```

After the fix, `p * 3` is decided by intervals instead of Z3, a caller whose value already has a narrower range passes it with no goal at all, and the value keeps the fact after the call. Two things change with the type: it is stored in the smallest integer that holds it (a C signature can change), and arithmetic with nothing wider expected happens at the range, so write `let d : u16 = p - 1 in`, not `let d = p - 1 in`.

## Keeping proofs cheap

Each goal is its own solver query, carrying the function's preconditions and everything before it. To keep queries small:

- **Functions are proof boundaries.** Move a loop body with a hard goal into a function with its own contract; the loop then sees only the contract.
- **Keep preconditions linear and quantifier-free.** A `forall` or a product in a `requires` is assumed in every goal of the function. Use element ranges and range-typed factors instead.
- **Split with `assert`.** An `assert` before a hard postcondition is proved on its own and then assumed.
- **Prefer a variant to a tag, a slice to a pointer and length, and a slice of records to parallel arrays.** Each removes a contract every caller would prove.
- **Measure.** `piac --verify --verify-stats` splits goals into those the types raised and those the contracts stated, with their costs, `--solver-cost` prints each goal's Z3 resource count, and `--goal-times` how long each took. `pia-fast-proofs` has the rest: `--verify-only`, `--proof-cache`, `--jobs`.

## Escape hatches, last

`assume` only in a `@trusted` file, listed by `--trust-report`; `@overflow(wrap)` only for arithmetic that is really modular (hashes, checksums); `--allow-unproved` only for a goal the verifier cannot prove yet, named one at a time; `unsafe` only to call a C function that has no contract. Each is a trusted item that a reader of the trust report has to accept.
