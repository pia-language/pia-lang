# 112. Core tuples and destructuring: a function returns several values, and patterns take values apart by copy, consume or ref

Date: 2026-12-03

Status: Accepted (Dean, 2026-12-03). Dean answered both questions on 2026-12-03: tuples land in 0.1.1, as an exception to the minor-release rule, and result elements may be named (see "Answers"). He then asked for full destructuring with refs and consumes (section 2) and accepted the result.

Note ([ADR 0118](0118-versioning-and-a-roadmap-without-version-numbers.md), 2026-12-06): the release this ADR calls 0.1.1 is 0.2.0, and a step outside 0.2.0's [cut](../roadmap.md#020-the-cut) goes to the next minor release. Where it names a later release, read the [roadmap](../roadmap.md)'s milestones. The exception to the minor-release rule below is no longer needed.

Builds [ADR 0040](0040-cpp23-standard-library-in-pia.md), section 9, and [ADR 0051](0051-variadic-generics-and-foreign-varargs.md), section 1 and step 2, which decided that tuples are a core type and never built them. Touches [ADR 0028](0028-error-propagation-and-cleanup.md) (`?`), [ADR 0030](0030-published-object-layouts.md) (layouts and the ABI), [ADR 0042](0042-lifetimes-liveness-and-escape-analysis.md) and [ADR 0103](0103-loans-end-at-writes-unless-kept.md) (loans), and [ADR 0092](0092-maps-and-sets.md) (maps).

## Context

Dean (2026-12-03): "we need core tuples so we can at least do multiple value returns so that we can say:

```
let e, inserted = insert m k v ?
```"

He had just decided that `insert` on every map returns the entry it found or made, `Pia.Mem.Map.spot`, rather than a `bool`, so that `let e = insert m k v ? in e <- v2` works on every map. Whether `k` was already there is the second thing a caller wants back, and today it can only ride inside the record, as `e.found`.

Tuples are designed but not built:

- [ADR 0040](0040-cpp23-standard-library-in-pia.md), section 9 (Dean, 2026-11-22): `(a, b, c)` is a value and `(u8, str, bool)` its type; `()` is `unit`; there is no one-element tuple; access is `t.0`, checked when compiled; a tuple is an anonymous record with fields `0`, `1`, ..., with a record's layout, ownership, modifier, borrow and contract rules; equality, order and hashing are structural; foreign code sees the C struct of its elements. Structured bindings are `let (a, b) = ...`, told apart from a function literal by the `=>`.
- [ADR 0051](0051-variadic-generics-and-foreign-varargs.md), section 1, restates it as the first step towards packs, and its step 2 ("core tuples") has not been started.
- [grammar.md](../grammar.md) lists tuple types, values and patterns under "Not yet in the grammar", and says "Pia has no tuple destructuring in `let` today".
- The library already works around the gap: `Pia.Mem.Map.entry` is a `{ key; value }` record "until Pia has tuples", and `spot` carries `found` because a function cannot return a second value.

Two things the earlier ADRs did not settle are what this one adds: how a function's several results read in its signature and contracts, and Dean's parenthesis-free `let e, inserted = ...`. It also says, for each part of the compiler that a tuple crosses, what a tuple does there, since a multiple return crosses all of them: `?`, the verifier, loans, and the ABI.

Prior art: OCaml and F# allow `let a, b = f x` without parentheses, and both return several values as a tuple, so a multiple return is not a separate feature. Go has multiple results that are not values (they cannot be stored or passed on whole), and named results. C++17 has structured bindings over `std::pair` and `std::tuple`, which are library types. Rust's tuples are core, its `let (a, b) = ...` needs the parentheses, and it has no named results. Swift has labelled tuple elements that are part of the type.

## Decision

### 1. Tuples as ADR 0040 and ADR 0051 specified them

Everything in ADR 0040, section 9, and ADR 0051, section 1, stands. In brief: `(e, true)` is a tuple value, `(spot, bool)` its type, and since types are values the two share one syntax, decided by Sema as for any other type-or-value (grammar.md, rule 6). `()` is `unit`, `(x)` is `x`. `t.0` and `t.1` read the elements, and `t.2` on a pair is a type error, not a proof goal. A tuple is the anonymous record whose fields are named `0`, `1`, ..., and two tuple types with the same element types are the same type. A buffer of tuples, `[(u32, f32)]`, is one buffer per element.

A tuple value always has its parentheses. Commas already separate attribute arguments, captures, `with` lists and import lists, and a tuple without parentheses would be read differently in each of them. Only a pattern may leave them out (section 2).

### 2. Destructuring: one pattern language for `let`, `match`, parameters and `for`

A pattern takes a value apart and binds names to its pieces. Tuples need it, but it is not only for tuples: records and variants already have patterns in `match` (`| { c; b } -> ...`, `| Some x -> ...`), and this section makes one pattern language of them that every binding position takes.

```ocaml
let e, inserted = insert m k v ? in               (* a tuple, parentheses optional *)
let (lo, hi) = bounds xs in
let { at; found } = e in                          (* a record, by field name *)
let { at = slot; _ } = e in                       (* renamed, and the rest ignored *)
let (q : usize), r = divmod a b in                (* a typed binder *)
let ((x, _), { len; _ }) = nested in              (* nested *)
let { borrowed name; inout age; _ } = person in   (* refs into person's fields, see below *)
let moved buf, n = packet in                      (* buf consumed out of packet *)
```

**Where patterns go.**

- **`let`**: a pattern is a name followed by a comma, a parenthesised list with a comma, a record pattern `{ ... }`, or a binder with a mode (below), ended by `=`. `let (x) => ...` and `let (x : u8) : u8 => ...` stay function literals: the head ends in `=>`, not `=`, as ADR 0040 planned. `let e, inserted = ...` cannot be anything else today, so it needs no lookahead past the first comma.
- **`match` arms**: the same patterns, which may be refutable there: `| (0, _) -> ...`, `| Some (k, v) -> ...`, `| Ok { at; found = true } -> ...`.
- **Parameters**, of named functions and lambdas: `let dist ((x0, y0) : (f32, f32)) ((x1, y1) : (f32, f32)) : f32 = ...` and `map (let ((k, v)) => k) entries`. The pattern names the pieces and the parameter's type stays written whole, so signatures and interfaces are unchanged; contracts may name the pieces.
- **`for`**: `for k, v in pairs do ... done` binds each element's pieces, with the same modes, so `for borrowed k, inout v in m do v <- v + 1 done` walks a map's entries in place once walks yield `(k, v)` pairs ([ADR 0105](0105-ranges-walks-and-set-operators.md)).

**What a pattern can be.**

- A name, `_`, or a typed name `(q : usize)`.
- A tuple of patterns, `(p, q)`, or `p, q` at the top of a `let`, a `for` or an arm.
- A record of field patterns, `{ at; found }`, where `at` means `at = at`, `{ at = slot }` binds `slot`, `{ at = (i, j) }` nests, and a mode goes before the field or the binder, `{ borrowed at }` or `{ at = borrowed slot }`. A record pattern names every field, or ends with `; _` to ignore the rest, so adding a field to a record finds every pattern that meant to see them all.
- A variant constructor with a pattern for its payload, `Some p`, `Ok p`, `Leaf { key; _ }`, in `match` only, since it is refutable.
- A literal, in `match` only.

A `let`, a parameter or a `for` takes only irrefutable patterns: names, `_`, typed names, tuples and records, nested. A refutable piece there is an error that says to use `match`. Arity, field names and element types are checked when compiled, so `let a, b = t` on a triple or `{ atx }` on a `spot` is a type error, never a proof goal.

**Modes: copy, consume or refer.** Each binder may carry one of the modes parameters and lambda captures already use ([ADR 0005](0005-parameter-modifiers.md), [ADR 0044](0044-function-values-and-lambdas.md)), so destructuring adds no keyword:

| Binder | The name is | The source afterwards |
| --- | --- | --- |
| `x` | a copy, when the element's type is copyable; otherwise the element, consumed out of the source | unchanged when copied; that element moved when consumed |
| `moved x` | the element, consumed out of the source, even when it is copyable (so a `@linear` or must-use element is visibly taken) | that element moved |
| `borrowed x` | a read-only ref to the element, in place | whole, and lent to `x` until `x`'s last use |
| `borrowed inout x` (or `inout x`) | a writable ref to the element, in place: `x <- v` writes the source's element | whole, written through `x`, and lent until `x`'s last use |

- **Consuming is per element.** Tuples and records get partial moves checked element by element, which the `moved` check does not do for records today (#171 merges moves across branches but treats a record as one value): after `let moved buf, n = packet`, `packet.1` is still usable, and `packet` whole or `packet.0` is a moved-value error. A source whose every non-copyable element has been consumed is consumed. Consuming needs an owned source: a `moved` binder on a `borrowed` parameter's element is an error, as moving out of a borrow is today.
- **A `@linear` element must be consumed exactly once.** A plain or `moved` binder consumes it, and the name is then a linear local. `_` on a linear or must-use (`result`) element is an error, since nothing would consume it; `borrowed` on one lends it without consuming it, so the source still owes that element's consumption. Matching a `@linear` record releases it, as it does today.
- **Refs are loans of the source**, under the rules every loan follows: a `borrowed` binder keeps the source from being moved, assigned, or passed `out` or `inout` while it is live ([ADR 0042](0042-lifetimes-liveness-and-escape-analysis.md)), unless the callee proves `@keeps` ([ADR 0103](0103-loans-end-at-writes-unless-kept.md)). Two `borrowed inout` binders into one source must name different elements, which the pattern shows when compiled, so they never alias. A ref binder needs a place to refer to: a named local, a parameter or a field path. On a temporary, such as a call's result, it is an error that says to bind the result first or bind by value, since the temporary would end at the `in`.
- **Refs into a ref.** When the source is itself borrowed, a `borrowed` binder reborrows from the same lender, so `let borrowed k, borrowed v = m.[i]` holds `m` lent, not a temporary.
- **A `ref` element stays a ref.** An element whose type is already a loan, such as `borrowed(m) spot` or `Pia.Mem.Map.ref v r`, is bound by value as that loan: `e` in `let e, inserted = insert m k v ?` is a loan of `m`, not of the tuple, and `e <- v2` writes through it as `m.[k] <- v2` does. The binder modes are about the tuple's own storage; the element's type says what it lends.
- **Consuming a container's element** is a call, not a pattern: `consume m k` returns an `option v` and `take m k` the value ([ADR 0103](0103-loans-end-at-writes-unless-kept.md), section 4). Patterns then take the result apart: `match consume m k with | Some (moved buf) -> ... | None -> ...`, and `let moved k2, moved v2 = take_entry m k` for a call that returns both.

**How each mode proves.** The verifier sees a destructuring as the reads and writes it stands for, through the paths records already take:

- A copy or a consumed binder adds `x = s.0` (or `x = s.f`), and no goal.
- A `borrowed` binder is the same fact; the loan checker, not the verifier, keeps `s` from changing while `x` is live, so the fact stays true.
- A `borrowed inout` binder writes back as an `inout` argument does today ([irgen.md](../irgen.md), "`inout` and `out` scalars and records"): at the ref's last use, `s.0` becomes `x`'s final value, so after `let { inout age; _ } = person in age <- age + 1`, the verifier knows `person.age = old person.age + 1`, and contracts about `person` see it. A writable ref into a buffer's element goes through the existing write-through path for views (#824).

**Rules every binder keeps.** No shadowing ([ADR 0022](0022-metaprogram-hygiene.md)): every name in a pattern must be fresh and distinct. A binder's type annotation carries modifiability, `let (buf : mutable [u8]), n = ...`, as a single `let` does. There is one binding form still: a pattern is the left side of a `let`, a parameter, a `for` or an arm, not a new keyword or binder ([ADR 0002](0002-single-let-binding-form.md)).

### 3. A function returns several values by returning a tuple

There is no separate multiple-return feature: a function that returns two values returns a pair, and the caller takes it apart with `let` or keeps it whole.

```ocaml
let divmod (a : u32) (b : u32) : (q : u32, r : u32)
  requires b > 0
  ensures a = q * b + r && r < b
= (a / b, a % b)
```

- **A result tuple may name its elements**, `: (q : u32, r : u32)`. The names are binders for the function's own contracts, as parameter names are: `ensures r < b` means `ensures result.1 < b`. They are not part of the type, so `(q : u32, r : u32)` is `(u32, u32)`, two functions whose results differ only in names have the same type, and a caller picks its own names when it takes the result apart. Naming is optional, and `result.0` always works. This reuses the parameter form `(x : t)`, so it adds no keyword (Dean, 2026-12-03).
- **Inside `result`**, `: result (e : spot, inserted : bool) oom`, the names bind in the contract's `match result with | Ok (e, inserted) -> ...` arm too, so a contract can name them once in the signature or again in the arm; the arm's pattern wins where both are written.
- **A function value's arrow type takes a tuple result like any other**: `(f : u32 -> (u32, u32))`.

### 4. Contracts and proofs see the record they already know

A tuple reaches the verifier as the anonymous record it is, through the paths records already take, so it costs no new encoding and no new kind of goal:

- `t.0` is a field read. `(a, b) = (c, d)` is `a = c && b = d`, as record equality is.
- `let a, b = t` adds the facts `a = t.0` and `b = t.1` and no goals. A postcondition about `result.1` reaches the caller's `inserted` through that fact, so `ensures inserted = not (old (has m k))` proves the caller's `if inserted then ...` branch exactly as a `bool` result would.
- Named results are spellings of `result.N`, substituted before the goal is built, so a named and an unnamed contract give the same goal and share a proof-cache entry ([ADR 0032](0032-parallel-sliced-cached-proving.md)).
- Structural `Eq`, `Ord` and `Hash` instances are written once, generically over the elements, and their laws are proved once for that definition ([ADR 0043](0043-generic-definitions-proved-once.md)), not per tuple type.

### 5. `?` unwraps the result, then the pattern takes the tuple apart

In `let e, inserted = insert m k v ?`, the `?` applies to `insert m k v`, as `?` always applies to the application before it, and the pattern takes apart the `Ok` payload. On `Err`, `?` propagates to the scope's handler as it does today ([ADR 0028](0028-error-propagation-and-cleanup.md)), and nothing is bound, so a `@linear` element can never be left half-consumed on the error path. `defer` and handlers need no change: they see a `result (spot, bool) oom` as they see any `result t e`.

A tuple of results, `(result a e, result b e)`, is not a result, and `?` does not apply to it; each element is unwrapped on its own, `let (x, y) = pair in let a = x ? in ...`. Combining several results into one is a library function over packs (ADR 0051, step 5), not a change to `?`.

### 6. Each element carries its own loans

A tuple element may be borrowed: `: result (e : borrowed(m) spot, inserted : bool) oom`. A tuple holds the loans of all its elements, and taking it apart hands each loan to the name that takes the element:

- After `let e, inserted = insert m k v ?`, `e` keeps `m` lent until its last use ([ADR 0042](0042-lifetimes-liveness-and-escape-analysis.md)) or a write to `m` ends the loan ([ADR 0103](0103-loans-end-at-writes-unless-kept.md)), while `inserted` is a plain `bool` with no loan, so it can be read after `m` changes.
- A tuple kept whole holds all its elements' loans until the tuple's last use, as a record does.
- `t.0` moves the element out when its type is not copyable, as a `moved` binder does: the other elements stay usable, and `t` whole does not (section 2).

For the maps this means the spot that `insert` and `entry` return becomes a real loan when tuples land: `e <- v2` goes through `put_at`, whose `@keeps` keeps the loan alive, and any other write to `m` between `insert` and `e <- v2` is an error when compiled, where today it is only a failed proof. That is the loan Dean described, and it lands with tuples in 0.1.1.

### 7. ABI and layout: a tuple is the C struct of its elements

- **Layout.** A tuple's layout is the record layout of its elements, chosen and published as for records ([ADR 0030](0030-published-object-layouts.md)), so a changed element type changes the published layout and fails to load until relinked. `result (spot, bool) oom` is laid out as any `result`: the tag, then the payload, which is that struct.
- **Parameters.** A tuple parameter is passed as its elements, in order, as a record parameter is ([codegen.md](../codegen.md#c-abi)).
- **Results.** In the first step a tuple result is written through a pointer to the C struct of its elements, the last argument, as a record result is today; a tuple that flattens to one scalar returns that scalar. Step 6 then returns any record or tuple of at most two integer or pointer words in registers, as clang does for such a struct on x86_64 System V (`rax:rdx`) and Apple arm64 (`x0:x1`), so `(usize, bool)` costs no store and load. That changes the C signature of existing record results, so it is a published-layout change that ADR 0030 already handles, and it is measured by the codegen benchmarks before it lands.
- **C headers and debug info.** The header generator names a tuple's struct from its element types, `pia_tuple_usize_bool`, with fields `_0`, `_1`, so the same tuple type has one C name wherever it appears. DWARF shows it as that struct (#658).
- **Pia IR and module interfaces** spell a tuple type by its element types, so two modules that both write `(usize, bool)` agree on the type without importing each other ([ADR 0079](0079-pia-module-format.md)).

### 8. What the maps return

- **Until tuples land**, every map's `insert` returns `result Pia.Mem.Map.spot oom`, as Dean decided. On `Ok e`, `k` is at `e.at` afterwards, and `e.found` says whether `k` was there before this insert. `put_at` branches on the slot rather than on `e.found`, so `e <- v2` after an insert always overwrites (agreed with the hash map thread on 2026-12-03). Sets keep returning `bool`, since there is no value to write through an entry.
- **When tuples land, still in 0.1.1**, `insert` returns `result (e : borrowed(m) spot, inserted : bool) oom`, where `inserted` is true when `k` was not there, and the spot it returns always has `found = true`. `entry` keeps returning a spot, since it does not insert. `Pia.Mem.Map.entry k v` becomes `(k, v)`, so `from_entries` takes `[(k, v)]`.
- **No migration rule.** Maps and sets were not in 0.1.0 (its `lib/Pia/Mem` has only `Alloc`, `Box` and `Vec`), so no released source uses `insert`, `spot` or `Map.entry`. The library and tests that use the interim spot form are rewritten in the PR that lands tuples (`e.found` to `not inserted`). Tuples themselves break nothing: `(a, b)` and `let a, b` are parse errors in 0.1.0. That PR says so with a `no-migration:` line.

### Amendment, 2026-12-12: `inout` binders on a variant's payload, as built

`match o.g with | Some (inout g) -> ...` is section 2's `borrowed inout` binder on a payload. `o` must be a mutable local or an `inout mutable` parameter, and the matched value `o` or one field of it, since only those can be assigned. At `g`'s last use the arm writes back `o.g <- Some g`, so the verifier sees the same tag and `g`'s final value as the payload. Until then `o` is lent to `g`, so the arm can neither read `o` nor change its tag. Codegen writes in place, and the write back folds away. A binder into a `@keeps` value is `@keeps` itself ([ADR 0103](0103-loans-end-at-writes-unless-kept.md), section 2), so its write back replaces no buffer and is allowed. A record pattern's `inout` binder follows the same rules. Its buffers may now be written when its source's may, and it writes back in an `if`'s branch too (#1361).

## Implementation steps

1. **Syntax.** Tuple types and values, `t.0`, named result elements, and the one pattern grammar (section 2) for `let`, `match`, parameters and `for`, with binder modes; `let a, b = ...` and `let (a, b) = ...` told apart from function literals by `=`/`=>`; grammar.md, with the "Not yet in the grammar" line removed. No existing source changes meaning, since `(a, b)`, `let a, b` and patterns outside `match` are parse errors today, and today's record and variant patterns in `match` keep their meaning (a record pattern that names fewer than all fields without `; _` is the one new error; the PR finds any in the tree and says `no-migration:` if there are none outside unreleased code).
2. **Sema.** Tuple types as anonymous records with structural identity, `t.N` checked, irrefutable patterns where they are required, arity, field and `_` rules, binder modes checked against the source (owned for `moved`, a place for refs, distinct elements for two `inout` refs), named results bound in contracts.
3. **IRGen, the loan checker and the verifier** through the record paths: tuple values, copy and consume binders as field reads with their facts, per-element moves (partial moves of tuples and records), `borrowed` binders as loans of the source, `inout` binders written back at their last use, `?` on a tuple payload (genTry), and patterns in parameters and `for`.
4. **Codegen and the ABI**: layout, parameters, pointer results, the C header name, DWARF.
5. **Structural `Eq`, `Ord` and `Hash`**, proved once.
6. **Register results** for records and tuples of up to two words, measured by the codegen benchmarks.
7. **Library**: map `insert` to `(spot, bool)`, the spot as a loan, `Map.entry` to `(k, v)`, `no-migration:` in the PR, since none of it was released; `tests/verify/tuples.pia`; the `pia-language` syntax table, `pia-porting`'s feature map, `docs/tour.md`, `docs/features.md` and `docs/status.md`.

Steps 1 to 5 and 7 make the feature and ship in 0.1.1, an exception Dean made to the rule that language changes go to a minor release, so that the maps ship with `let e, inserted = insert m k v ?` rather than changing again in 0.2.0. Step 6 is a performance step and may follow in 0.2.0, since it changes the C signature of existing record results.

## Consequences

- `let e, inserted = insert m k v ?` works, and multiple returns are ordinary values that can be stored, passed, compared and put in buffers, unlike Go's.
- No new keyword, and one binding form still: a tuple is a value, and one pattern language, with the modes parameters and captures already use, takes values apart in every binding position.
- Records and tuples get per-element partial moves, which records lacked, and in-place refs into a value's pieces, so taking a field by reference or consuming it no longer needs a helper function or a copy.
- The verifier, loan checker and codegen reuse their record paths, so the new cost is mostly in the parser and Sema, and tuples prove as cheaply as records do.
- Records that exist only to return two values, such as `Map.entry`, can go before any release depends on them.
- Returning small records in registers (step 6) changes the C signature of existing functions with record results, so C callers relink against the new published layout.
- ADR 0051's packs (steps 3 to 6) can start, since a pack is a tuple.

## Alternatives considered

- **An `out` parameter**, `insert m k v (inserted : out bool)`, which works today. It reads backwards at the call, cannot be ignored with `_`, and is not what Dean asked for.
- **A named record per function**, as `spot` is today. Every multiple return needs a type, a name and field names, and the caller cannot pick its own names.
- **Tuple values without parentheses everywhere**, as OCaml allows. The comma already separates attribute arguments, captures, `with` lists and imports, and a value spelled `a, b` would need a precedence rule in each; patterns are the one place it is unambiguous and the one Dean asked for.
- **Labels in the tuple type**, as Swift has. Then `(q : u32, r : u32)` and `(u32, u32)` would be different types, and the caller's names would have to match the callee's. Names that are binders for contracts only give the readability without that.
- **Go-style multiple results that are not values.** They cannot be passed on or stored whole, and packs need tuples anyway.

## Answers

Dean, 2026-12-03, on decision cards:

1. **Release**: tuples and multiple returns land in 0.1.1, as an exception to the minor-release rule (0.2.0 was recommended).
2. **Named results** for contracts, `: (q : u32, r : u32)`: yes, optional, as binders only, not part of the type.
