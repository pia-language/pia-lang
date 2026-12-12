# 103. A write to a lender ends its loans, unless the callee proves it keeps them

Date: 2026-12-01

Status: Accepted (Dean, 2026-12-01). As built in step 1, `@keeps` is checked structurally in IRGen rather than by a verifier goal (section 2): a buffer can only move by being replaced, and every way to replace one is rejected.

Builds on [ADR 0004](0004-strongest-guarantee-by-default.md) (the strongest guarantee is the default), [ADR 0042](0042-lifetimes-liveness-and-escape-analysis.md) (loans end at their last use) and [ADR 0092](0092-maps-and-sets.md) (maps and sets, whose dense tables move their entries).

## Context

Dean (2026-12-01), on the hash tables of ADR 0092: "Can we not have a theory for hashes and collision resolution and prove that? Likewise for elements in a hash map, that their motion invalidates references, and that the protocol is sound and provable at build time."

The first half is built. `Hash`'s law, the `table` invariant and the `stored`/`paired` model prove that a search misses nothing and that growth and backward-shift erase keep every entry ([ADR 0092, amendment](0092-maps-and-sets.md#amendment-2026-12-01-the-dense-tables-as-built-step-4)). The second half is not, because of one rule of today's borrow checker (docs/irgen.md, "Writable loans"):

> A lender may be passed `inout` while it is lent, as `alloc` updates its allocator: the callee's contract is what keeps the earlier loans valid. Passing it `out` makes it anew, so that is an error while it is lent.

Nothing checks that the callee's contract says so. This program is accepted today:

```
let ticket = type { n : u8 }
let lend (p : borrowed pool) : borrowed(p) ticket = { n = p.cap }
let bump (p : inout mutable pool) : unit = p.cap <- 1

let f (x : u8) : u8 =
  let p : mutable pool = { cap = x } in
  let t = lend p in
  bump p;          \ accepted: 't' is still live
  t.n
```

A hash map makes the gap concrete. If `find` returned a view of one value slot borrowed from the map, `insert` could grow the table and move every entry to new storage, and `erase` shifts the entries after the hole back by one. A view taken before either would see the wrong entry, or freed memory once [ADR 0100](https://github.com/pia-language/pia-lang/pull/734)'s freeing allocators give the old buffers back. C++ says which `unordered_map` operations invalidate references in prose, and Rust's borrow checker forbids every write while a reference lives. Neither proves which writes are safe.

Prior art: Rust rejects any `&mut` use of a lender while a shared loan is live, with no exception a callee can earn. C++'s standard library lists invalidation rules per container in prose. Prusti and Creusot prove Rust code against a model of each loan, the "prophecy" of the value it will have when the loan ends.

## Decision

### 1. A write ends the lender's loans by default

Passing a lent value `inout` is an error, as passing it `out`, moving it or assigning it already is. The error names the live loan and its later use, as today's errors do:

```
error: 'p' is lent to 't', so it cannot be passed to 'bump', which may move what 't' views, here; 't' is used later, at 9:3, and a borrow lasts until its last use
```

This is the strongest guarantee, so it is the default (ADR 0004).

### 2. `@keeps` is the opt-in, and the callee proves it

An `inout` parameter marked `@keeps` promises that every loan taken from the argument before the call is still valid after it: `(@keeps m : inout mutable hash_map k v r)`. A lent value may be passed to such a parameter.

The promise is checked, not trusted. A buffer moves only when something replaces it: an assignment to a field that holds one, an assignment to the whole value, or passing the value to a parameter that may do either, an `out` one or an `inout` one that is not `@keeps`. A slice cannot be assigned whole. So IRGen rejects each of these when its target is a `@keeps` parameter, or a part of one, and holds a buffer at any depth (a slice field, or a region field such as `vs : borrowed(r) mutable [v]`). Writing elements in place, and assigning fields that hold no buffer, stay allowed. A callee that only writes in place passes with no annotations, and one that reallocates or swaps in a new buffer is an error that names the field. The rule is checked when the function is built, so the storage it keeps costs no goal.

An `inout` pattern binder into a `@keeps` value, such as `Some (inout g)` on `o.g` ([ADR 0112](0112-core-tuples-and-multiple-results.md), amendment of 2026-12-12), is `@keeps` itself: it may write the elements, not replace a buffer, and its write back into `o` is then allowed.

An interface carries `@keeps` with the function, so a caller in another module relies on the proof made in the module that defines it ([ADR 0039](0039-module-and-interface-syntax.md)).

### 3. What a kept loan sees afterwards is ordinary contracts

`@keeps` says the storage stayed put, not that its contents did. A view is modelled as its lender and an offset, so a read through a view after a call reads the lender's current elements. What the caller then knows about them is what the callee's postconditions say, as for any `inout` argument. A function that changes one slot says so: `ensures forall (j in 0 .. len m.vs). j = i || m.vs.[j] = (old m).vs.[j]`.

Today a write through a view does not reach the lender's elements in the verifier's model (docs/irgen.md, "Writable loans"). This change closes that gap as well.

As built in step 2, a view is not yet read through to its lender. Instead, after a `@keeps` call, every buffer that borrows from the argument gets unknown elements and keeps its length. That is sound: before it, a view read before the call was still believed after it, so `let v = view p in poke p; v.[0]` proved the old element although `poke` had written it. Reading through, so that the callee's postconditions reach the view, is left for later.

### 4. The hash map protocol: the ways to reach a value

Dean (2026-12-02): "I need multiple ways to do it and not a single way. There should be an explicit consume/take API just like with a box that moves whatever was in the slot into the stack or another container that has `assign`. An API for a reference borrow or lease should sit beside one that borrows a handle that has explicit operators."

So `Pia.Mem.HashMap` offers several ways to reach an entry's value, side by side. A caller picks the one that fits, and each is proved against the `table` invariant.

**Move it out.** As with a box's `take` and `consume` ([ADR 0046](0046-box-over-a-type-or-a-concept.md)), the value leaves its slot and the entry is erased. Dean (2026-12-02) wants a second take of the same key to be a compile error, so the plain form states that the key is there and that it is gone afterwards:

- `take m x : v` requires `has m x` and ensures `not (has m x)`, with every other key unchanged. A second `take m x` is then a failed precondition, which is a compile error, unless an `insert m x` came between. The proof follows the map's contents, so it tells a repeated take from a take of another key or a take after a reinsert, which a linear or typestate rule could not.
- `consume m x : option v` has no precondition, for a key not proved present.
- `move m x d : bool` moves the value into `d`, any container that meets a new concept `Assignable c v`, whose one requirement is `assign (d : inout mutable c) (x : moved v) : unit`. A box, an option cell and a vector's push meet it. So does every function of one argument that returns `unit` (Dean, 2026-12-02): the prelude adapts it, `assign (f : inout (v -> unit)) (x : moved v) : unit = f x`, so `move m k f` hands the value to `f`, and `f <- x` calls it. A lambda with an `inout` capture is the usual such function, a sink that writes where it was made. A function that returns anything else does not meet it, since `<-` would drop its result. This makes a function, a container and a receiver's `value` completion ([ADR 0106](0106-senders-and-receivers.md)) one kind of sink.

```
let x = take m k in
let y = take m k in   \ error: failed: the precondition of 'take' holds
```

All three erase the entry, which shifts the entries after it, so they take `m` as plain `inout` and end every loan from it.

**Lease a reference.** `find m x : option (borrowed(m) ref v)` lends the value, which the caller reads and writes in place through the `ref` proxy below, in one probe whether or not `x` is present. While the lease is live, `insert`, `erase`, `reserve`, `take`, `consume` and `move` are rejected at build time. `update m x { val = v }` is allowed, since it is `@keeps`, and afterwards the view's element is unknown until read again (section 3, as built).

An earlier draft also lent a handle, `slot m x`, with named operations `at`, `set` and `swap`, so that facts would survive a write. `m.[k]` gives the same borrowed reference with better syntax, and keeps its facts once `ref` reads through (step 4), so Dean dropped it (2026-12-02). Writing goes through `<-`: Dean (2026-12-02), "Some of them could even be actual operators like `<-` calling an `assign` function." So `d <- v` on anything that meets `Assignable` calls `assign d v`, as `<-` on a mutable binding assigns it today.

**Index it.** Dean (2026-12-02): "`m.[k]` should be a meaningful alias to a borrowed mutable ref of the value associated with k." So `m.[k]` is a place, as `xs.[i]` is for a slice, with `has m k` as its goal where a slice has its bounds goal:

- read: `m.[k]` reads the value;
- write: `m.[k] <- v` writes it in place, so it is `@keeps m`;
- bind: `let r = m.[k] in` lends `r : borrowed(m) ref v`, with no `option`, since the key is proved present. While `r` is live, everything that moves entries is rejected, as for `find`. Dean (2026-12-02) does not want `r.[0]`: `r` is a proxy for the value. `r <- x` writes through it, by calling `assign` (the `Assignable` concept above), and `r` where a value is wanted reads through it. `ref v` is a library type over the one-slot view, so it needs no new storage, but reading through it where a `v` is expected is a compiler change, made with step 4. The loan ends at `r`'s last use (ADR 0042), as every loan does. To end it where the reader can see, `drop r` (Dean, 2026-12-02): `ref` defines `drop (r : moved ref v) : unit`, which does nothing, so the call moves `r`, any later use of `r` is the moved-value error, and the map may be written again from that line. No keyword is added. A guarded handle on a concurrent map would release its lock there too.

Today `.[ ]` is built into the syntax for slices, not an operator a library defines (ADR 0008 covers infix operators only). So `.[ ]` becomes a prelude metaprogram, as `+` is (Dean, 2026-12-02): `a.[b]` expands to `index a b`, the one requirement of a concept `Indexable c i v` with a spec `valid c i : bool`: `index (c : borrowed mutable c) (x : i) : borrowed(c) ref v requires valid c x`. A slice meets it with `valid xs i = i < len xs`, which is today's bounds goal, so `xs.[i]` means what it does now; a hash map meets it with `valid m x = has m x`. Every form above follows from `index`: `m.[k] <- v` is `index m k <- v`, which is `assign` on the proxy, and a read is the proxy read through. A key not proved present goes through `find`, whose `option` makes the miss explicit and probes once. A set's element is its key, and writing it would change its hash and so its slot, which is motion, so a set indexes read-only (Dean, 2026-12-02): `index (s : borrowed c) (x : k) : borrowed(s) k`, the stored element equivalent to `x`, with no `ref` and no `<-`. A map's key is read-only for the same reason; only its value is a `ref`. To change a set's element, `take` it and `insert` the new one. Every operation in this section is built for the hash set as well as the hash map, less those that write a value. That is its own step, after the named operations.

**Upsert with `entry`.** A key that came from outside may or may not be present, and the caller wants to insert it or change it in one probe (Dean, 2026-12-02). `entry m k ?` probes once and returns a handle on `k`'s slot. On a miss it first makes room, growing the table if it must, so its one possible failure is at the `?` on the lookup and never at the write:

```
let e = entry m k ? in
e <- v                          \ insert or overwrite; cannot fail

match entry m k ? with          \ or by case
| occupied r -> r <- r + 1      \ r : borrowed(m) ref v
| vacant s -> s <- 1            \ s fills the slot made ready for k
```

- On a hit it allocates nothing; on a miss it allocates at most once, before it returns.
- It takes `m` plain `inout`, since growing moves entries, so it ends earlier loans; the handle is a new loan, and while it is live `m` cannot be written except through it.
- After `e <- v` the model has `k` with `v` and every other key as before, so a later `m.[k]` proves with no probe of its own. A `vacant` handle dropped unwritten leaves `m` without `k`: the room it made stays as capacity.
- For a set, `entry s x ?` with `e <- ()` inserts `x` if absent.

**Update in one operation.** Since a key cannot be written in place, changing one is a single operation that does the erase and the insert together (Dean, 2026-12-02). `update` takes the entry's new contents as a record, and which fields the record has chooses the overload:

```
update m k { val = v2 }               \ the value only: in place, @keeps m, cannot fail
update m k { key = k2; val = v2 } ?   \ the key too: the entry moves to k2's slot
update s x y ?                        \ a set: the element x becomes y
```

- Each requires `has m k`, as `m.[k]` does, and a key change requires `not (has m k2) || k2 = k`, so it can never overwrite another entry by accident. The contract says the model lost `k`, gained `k2` with `v2`, and kept every other key.
- A key change erases, which shifts later entries back, and inserts, which can probe off the end of the dense table and make it grow (ADR 0092). So it takes `m` plain `inout`, ending every loan from it, and returns `result unit oom`. When `k2` lands in the same bucket as `k`, it rewrites the slot in place, with no shift and no growth. In a node container a key change relinks one node and never allocates, so there it cannot fail and drops the `result`.
- The value-only form is what `update m x v` was, and keeps `@keeps`, so a lease or `ref` from `m` survives it.

**Swap and assign whole containers.** (Dean, 2026-12-02.)

```
swap a b               \ exchange contents: O(1), no allocation
a <- b                 \ move b into a; b is moved, a's old storage is given back
a <- copy b ?          \ a copy allocates, so it is fallible and says so
```

- `swap (a : inout mutable c) (b : inout mutable c) : unit` exchanges the two containers' buffers and counts, and its contract exchanges their models. Both have the same type, so the same allocators and region, and each buffer goes back to the allocator that made it. It replaces buffers, so it is not `@keeps`: it ends every loan from either.
- `a <- b` is the assignment a mutable binding already has, with `b` moved, so a later use of `b` is the moved-value error. `a`'s old buffers are dropped first, given back through its allocator (ADR 0072, ADR 0100). Assigning a lent container is already an error (section 1).
- A copy is never implicit. `copy b ?` builds a new container of `b`'s size from `b`'s allocators, one reservation and one `?`, and `a <- copy b ?` assigns it.

| Operation | Moves entries? | Signature |
| --- | --- | --- |
| `take m x` (requires the key), `consume m x`, `move m x d` | erases the entry, shifting later ones | plain `inout` |
| `find m x` | no | lends `option (borrowed(m) ref v)` |
| `update m k { val = v }` | no | `@keeps m` |
| `update m k { key = k2; val = v }`, `update s x y` | erases and inserts, shifting and maybe growing | plain `inout`, returns `result unit oom` |
| `m.[x]`, `m.[x] <- v`, `let r = m.[x]` (requires the key) | no | the write is `@keeps m`; the binding lends `borrowed(m) ref v`, a proxy |
| `insert m x v` | may grow, so may move every entry | plain `inout` |
| `swap a b`, `a <- b`, `a <- copy b ?` | replaces the storage | plain `inout`; `copy` returns `result c oom` |
| `entry m x ?` (upsert) | may grow on a miss, before it returns | plain `inout`; lends `borrowed(m)` an `occupied` or `vacant` handle |
| `erase m x` | shifts the entries after the hole | plain `inout` |
| `reserve m n` | may grow | plain `inout` |

The node `hash_map`, whose entries live in a pool and never move, will give `@keeps` to `insert` and `erase` too, which is the reason to choose it.

### 5. Migration

Source that passes a lent value `inout` is rejected after this change. A migration rule, `keeps-loans` ([ADR 0073](0073-prover-identity-abi-version-and-advisories.md)), adds `@keeps` to each `inout` parameter that its function's result or another of its parameters borrows from, as in `take (p : inout mutable pool) : borrowed(p) ticket` or `push (v : borrowed(m) inout mutable vec) (m : inout mutable bump)`. That is the callee its callers pass a lender to while a loan is live. piac then checks that it keeps its loans, or rejects it and shows where the old program was unsound. A call the rule does not cover is reported by piac, naming the parameter to mark.

## Steps

1. The default and `@keeps`, checked in IRGen, with tests in `tests/irgen/borrow_keeps_errors.pia`, `tests/irgen/borrow_keeps_sig_errors.pia` and `tests/verify/borrow_keeps.pia`, and the migration rule `keeps-loans` (`tests/migrate/keeps_loans.pia`). Built in PR #768.
2. After a `@keeps` call, the loans from its argument forget their elements (section 3, as built), `tests/verify/borrow_keeps_forget.pia`.
3. In `Pia.Mem.HashMap`: `take`, `consume`, and the `Assignable` concept with `move`; `find`; both forms of `update`; `entry`; and `swap` and `copy`, for maps and sets. The table above goes in docs/library.md.
4. `.[ ]` becomes a prelude metaprogram that expands to `index` of a concept `Indexable`, slices meet it with today's meaning, and `Pia.Mem.HashMap` meets it (section 4, "Index it"). Built for the hash map and set first, with these differences, each for a reason found in building it:
   - **Lookup.** `.[ ]` on a slice is still built into IRGen. On a named record, IRGen calls into the module that defines the record's type, found from the type's name, as a record's `drop` is found. The expansion needs the operand's type, which a prelude metaprogram does not have. Generic code over an `Indexable` concept waits until something needs it.
   - **Where `ref` lives.** `ref v r` lives in `Pia.Mem.Map`, beside `Assignable`, so importers of a map need no new import. It carries the slot `at` as well as the one-cell view.
   - **Reads and writes.** The verifier does not tie a slot's elements to its lender (section 3), so these go through calls whose contracts state the map's model:
     - a read is `value m k` (one search);
     - a ref read is `read m k r.at` (no search);
     - `r <- v` and `m.[k] <- v` are `set m k r.at v` (no second search).

     The key is passed twice, so it must be a literal or a name that cannot change.
   - **Writes through a view.** Writing through any view now reaches its lender, which must be writable. The lender's buffers of that element type forget their elements (#824).
   - **Upsert.** `entry m k ?` returns a plain `spot` (`at`, `found`), not the `occupied`/`vacant` variant above: one handle serves both cases, `e.found` tells them apart, and `e` reads through, as a ref does, where it was found. `e <- v` calls `put_at m k e v`. The handle is not a loan; a write to `m` between `entry` and `e <- v` leaves `put_at`'s precondition unproved instead of being rejected at build time. The `match` form waits on matching a handle by case.
   - **Insert gives the spot** (Dean, 2026-12-03). A map's `insert m k v ?` returns `k`'s `spot` with the old bool, as the tuple `(e, inserted)` of [ADR 0112](0112-core-tuples-and-multiple-results.md), section 8, for every map, so `let e, inserted = insert m k v ? in e <- w` overwrites with no second search. The spot's `found` is true. `put_at` requires only that the slot hold `k` or be `vacant` for it, and branches on the slot, not on `e.found`. A set's `insert` keeps its bool. The migration rule `insert-gives-spot` (`tests/migrate/insert_gives_spot.pia`) reads an old use of the bool out of the tuple.
   - **The lint.** `double_probe` flags `if contains m k` (or `has`, or `not` of either) whose branch searches `m` for `k` again, and names the one search that replaces both: `entry` for a write, `consume` for a removal, `find` for a read. It compares the container and key by name, so it misses a key computed twice.
   - **Still to come.** A set's `entry`, and an `Indexable` concept for generic code.

## Consequences

- A loan's validity across a call is proved, so no program can read through a view after its storage moved.
- A callee that only writes in place pays nothing at proof time: the check is structural, made when the function is built.
- The attribute is one more thing to learn. It appears only on functions that are called while their argument is lent. Allocators lend through regions, not through the allocator itself, so they need none; step 1 counts the rest across the library and tests.

## Dean's answers

On 2026-12-02 Dean accepted section 4 as amended that day, with ADRs 0105 and 0106: "All three LGTM."

### 2026-12-01

1. Should a write end loans by default, with `@keeps` as the proved opt-in? Yes.
