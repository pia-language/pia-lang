# 105. Ranges, walks and set operators over containers

Date: 2026-12-02

Status: Accepted (Dean, 2026-12-02)

Note ([ADR 0118](0118-versioning-and-a-roadmap-without-version-numbers.md), 2026-12-06): the release this ADR calls 0.1.1 is 0.2.0, and a step outside 0.2.0's [cut](../roadmap.md#020-the-cut) goes to the next minor release. Where it names a later release, read the [roadmap](../roadmap.md)'s milestones.

Builds on [ADR 0008](0008-operators-via-metaprograms.md) (operators are metaprograms), [ADR 0040](0040-cpp23-standard-library-in-pia.md) (node containers expose cursors), [ADR 0092](0092-maps-and-sets.md) (maps and sets) and [ADR 0103](0103-loans-end-at-writes-unless-kept.md) (a write to a lender ends its loans; `m.[k]`, `find`, `entry` and the `ref` proxy).

## Context

Dean (2026-12-02), after ADR 0103's access forms: "So now I need 'range' operations", and, on walks, key ranges and bulk operations: "Yes, and I also need other range operations like splice and set operations that should be metaprogram operators."

ADR 0103 gives one entry at a time. This ADR gives many: a key range of an ordered map, a walk over every entry, the bulk operations a walk cannot do safely, and set algebra. Each goes through the loan rules of ADR 0103, so none can invalidate what another holds.

The one constraint that shapes all of it is allocation. A set union builds something new, and building can fail, and Dean does not want a fallible operator, `(a | b)?`, or a new one, `<-?`. So the operators build nothing.

Prior art: C++20 ranges compose lazy views and materialise them with an algorithm over an output iterator; `std::set_union` writes into one. Python's `set` operators and `dict |` (3.9) build new objects. Rust's `BTreeSet::union` returns a lazy iterator, and `HashMap::retain` and `extend` are the bulk forms.

## Decision

### 1. A view is a loan of a container's entries

A view lends from its container, as `r = m.[k]` does in ADR 0103, so while it is live everything that moves entries is rejected, and writing a value in place through it is allowed. Its contents are stated in the container's model (ADR 0092's `keys`/`vals`), so a contract over a view is a contract over the map.

- `m.[lo .. hi]` is the entries with keys from `lo` up to `hi`, in key order, for an ordered map or set. It is `.[ ]` with a range argument: `index m (lo .. hi)` through `Indexable` (ADR 0103, section 4), as `xs.[a .. b]` is a sub-slice. Ordered containers only: a hash map has no key order.
- Ranges may leave an end open (Dean, 2026-12-02): `m.[lo ..]` is every key from `lo`, `m.[.. hi]` every key before `hi`, and `m.[..]` every entry. The same holds for slices, where `xs.[i ..]` is `xs.[i .. len xs]`. An open end is a range whose missing bound is the container's own, so the bounds goal is only on the end that is written.
- `all m` is `m.[..]`, every entry, and is the only form a hash map has.

### 2. Walks: `for e in v do`

`for` takes any view, not just `lo .. hi`, through a concept `Iterable v e` whose requirements are a cursor's `first`, `next` and `done`, proved valid by the container's invariant (ADR 0040's cursor). In a map's walk, `e.key` reads the key and `e.val` is a `ref v`, so `e.val <- x` writes the value in place. A key, and so every element of a set, is read-only, since writing it would move it (ADR 0103, section 4):

```
for e in all m do
  e.val <- e.val * 2
done
```

The walk is a loan, so `insert`, `erase`, `take`, `put` and `entry` on `m` inside it are build-time errors. A walk over `m.[lo .. hi]` visits keys in order; one over a hash map visits slots in table order, which the model leaves unspecified.

### 3. Bulk operations, for what a walk forbids

- `retain m f` keeps the entries `f` accepts, in one pass. For the dense hash map it is one backward-shift sweep, not one shift per erased key.
- A pipeline may end in any `Assignable` sink (ADR 0103, section 4), a function of one argument included: `all m |> map (let (e) => e.val) |> into (let [inout total] (x) => total <- total + x)` is a `for_each`.
- `extend m v ?` inserts every entry of view `v`, reserving once from `v`'s size first, so it fails at most once, before it changes `m`.
- `v ~> d` splices (Dean, 2026-12-02): it moves the entries of `v`, a view of its source, out of the source and into `d`. The prelude spells `~>` as `splice v d`. It reads source to sink, so a `|>` pipeline can end in it: `s.[lo ..] |> filter (let (x) => x.hot) ~> d`. The view must have one source to take from, so a range, or a range filtered: a view of several containers, as `a & b`, ends in `extend` instead, which copies. It cannot fail, so it needs no `?`. Node containers relink nodes and allocate nothing. A flat destination requires `room d (len v)`, which a `reserve d n ?` before it gives, as `entry` keeps its one fallible step apart from `<-` (ADR 0103).

  Amended (Dean, 2026-12-07): the prelude spells `~>` as `move v d`, not `splice v d`, and `splice v d ?` is a separate fallible function. For the B+ tree map, `m.[lo .. hi] ~> d` is `move m lo hi d`, which requires `spare d (inside m lo hi)`, room in `d` for the range's keys, which `reserve d (count m lo hi) ?` gives; `splice m.[lo .. hi] d ?` reserves that room itself and then moves, and on `Err` neither container's keys have changed. IRGen takes the range view apart into the container and its bounds for both.

Each states its effect on the model: `retain` keeps exactly the keys `f` accepts, and `v ~> d` moves exactly `v`'s keys, leaving every other key of both containers as it was.

### 4. Set operators are views, so they cannot fail

The prelude already spells `|`, `&`, `^` and `-` as `bor`, `band`, `bxor` and `sub` (ADR 0008). Sets, and maps by key, overload them, and each returns a view that borrows both operands:

| Operator | Function | View of |
| --- | --- | --- |
| `a \| b` | `bor` | union |
| `a & b` | `band` | intersection |
| `a - b` | `sub` | difference |
| `a ^ b` | `bxor` | symmetric difference |
| `a <= b` | `le` | `bool`: `a`'s keys are all in `b` |
| `a = b` | `eq` | `bool`: the same keys (and values, for maps) |

A view allocates nothing, so an operator never needs `?`. It is walked like any view, or built into a container with one fallible call:

```
for x in a & b do ... done          \ walk, no allocation
let c = with_capacity 0 ? in
extend c (a | b) ?                  \ build: one reservation, one '?'
```

Its model is the set operation on its operands' models: `has (a | b) x = (has a x || has b x)`. So a proof about `a | b` needs no lemma about the walk. Over ordered containers a view is a merge walk, `O(|a| + |b|)`. Over hash sets it walks one operand and probes the other: `a & b` walks the smaller one and `a | b` walks `a` then `b - a`, expected `O(|a| + |b|)`.

On maps the operators act on keys, and values follow a fold from left to right, so a later map overwrites an earlier one (Dean, 2026-12-02), as Python's `d1 | d2` does. `a | b | c` is `a`, then `b` written over it, then `c`: `val (a | b) x = (if has b x then val b x else val a x)`. So `a & b` takes `b`'s value for each key both have, `a - b` keeps `a`'s, and `a ^ b` takes whichever map has the key. A merge with any other rule, as summing counts, is `fold` with a function, not an operator.

Because a view borrows its operands, `a <- a | b` is the existing loan error: `a` is lent to the view. The in-place forms are named: `extend a (b - a) ?` for union, `retain a (let [borrowed b] (x) => has b x)` for intersection.

### 5. A range DSL, proved by a theory

Dean (2026-12-02): "This then starts becoming a range processing DSL which could be trivial to implement with theories, concepts, and could be a showcase for 0.1.1."

Views compose. Adaptors take a view and return one, and `|>` chains them, as in ADR 0091's layer DSL:

```
let hot = (a & b) - c |> filter (let (x) => x.count > 10) |> map (let (x) => x.id) in
extend out hot ?
```

- **Concepts.** `View v e` is `Iterable` plus a model. Every adaptor is an ordinary generic function over `View`: `filter`, `map`, `zip`, `take`, `drop`, `take_while`, `enumerate`, and the set operators of section 4. Consumers are `extend`, `fold`, `count`, `any`, `every`, `first`, and `for`.
- **A theory.** `Pia.Range` gives a view's model as a finite sequence, or a finite set for set views, with one law per adaptor: `has (filter f v) x = (has v x && f x)`, `len (map g v) = len v`, `has (a | b) x = (has a x || has b x)`. A pipeline's contract follows from the laws, so a proof about `hot` above needs no lemma about loops. The laws are checked against a model (ADR 0102), not trusted.
- **Fusion by construction.** Each adaptor is its own concrete type over its input (a lambda's type is its captures, ADR 0044), so a chain compiles to one loop with no allocation and no indirect call, as C++ ranges do, with no optimiser pass to trust. Only `extend` allocates, once.
- **Showcase** (Dean chose on a card, 2026-12-02). First, Ben Hoyt's count-words benchmark (github.com/benhoyt/countwords, MIT; the King James Bible ten times over, public domain): a pipeline builds the corpus's word distribution, extended to a bigram distribution `P(w2 | w1)` kept as exact counts, with the proof that each conditional distribution sums to 1 and the counts sum to the number of tokens. It is compared with that repository's C, C++, Rust, Go and Zig versions, and its bigram part with our own C++ and Rust ports, with build times. Second, the One Billion Row Challenge (github.com/gunnarmorling/1brc, Apache 2.0) as the fork/join showcase of [ADR 0106](0106-senders-and-receivers.md): per-station `{min, max, sum, count}` is a commutative monoid, so the parallel join is proved equal to the sequential fold.

Amended (Dean, 2026-12-11, "I want both"): a view is a run-time value, and how each one is built depends on whether it escapes.

- **A view that does not escape is inlined.** A pipeline walked, counted, folded or extended where it is written becomes one loop over its source's walk protocol, with no view record: `for x in m.[lo .. hi] |> filter p |> map g` is the key-range walk with `if p e then (let x = g e in body)` inside. Nothing about the view outlives the statement, so it needs no loan in a record.
- **A view that escapes carries its layering in its type.** A view returned, stored in a record, or passed to a function has a type that names its state and each adaptor over it, `filter_view (range_view m) p`, so the loop is expanded later, where the view is finally walked, by the same rule. `range_view` holds its container by loan (records that hold a loan, with ADR 0103's rule that a write to the lender ends it), and each adaptor's lambda is its own type (ADR 0044), so the expansion has no indirect call.
- **One meaning.** Both ways give the same loop and the same contract, from `Pia.Range`'s laws: escaping only delays when the loop is built. A generic function over `View` is proved once against the laws, and each instance expands to the inlined loop.
- **Count-words is in the release** (Dean, 2026-12-11, on a card): owned strings and the benchmark (#1141) ship with the pipelines, as section 5's first showcase.

Fork, join, errors inside a pipeline and placement go through senders and receivers ([ADR 0106](0106-senders-and-receivers.md)): a view is a sender that completes in place (Dean, 2026-12-02).

## Steps

1. `Iterable` and `for e in v`, with `all m` for the dense hash map and set, `retain` and `extend`.
2. Set operator views over hash sets and maps, with their model contracts.
3. `Pia.Range`: the `View` concept, the adaptors and consumers, the theory with its model, and the showcase (section 5). Amended (2026-12-11), in order: open ends; records that hold a loan and `range_view`; walks that lend their container and write through `e.val` (#1268); `|>`, `View`, the laws and `filter`, `map`, `count` and `extend`, inlined where they do not escape; set operators as view values and nested expressions such as `(a & b) - c`; the rest of the adaptors and consumers, with `fold` over an unordered view requiring a commutative monoid; filtered moves; the showcase page (#1269). Tracked in #1266.
4. With the B-tree (#661): `m.[lo .. hi]`, ordered merge views, and `~>` for node containers.

As built, step 1, walks (tests/std/hash_map_walk.pia, tests/irgen/walk_errors.pia):

- **The protocol.** `for e in m` asks the module that defines `m`'s type for `begin m`, `more m c`, `item m c`, `advance m c` and the measure `left m c`, with the spec `cursor m c` as the loop's invariant, as `.[ ]` asks for `index` (ADR 0103, step 4). The section's `first`, `next` and `done` are renamed: `done` is a keyword, and the B-tree's `first` and `next` (#829) are queries for a key's successor that return an `option`.
- **The container, not a view.** A walk's functions take the container and its cursor. A view would be a record that holds the container's buffers, and the verifier does not yet tie the elements of a buffer inside a returned record to its lender (ADR 0103, section 3), so `item`'s contract would say nothing about the map. `all m` is `m` itself. Views of their own (ranges, the set operators) wait for the verifier to read through a view to its lender.
- **Elements.** A map's walk gives `Pia.Mem.Map.entry k v`. Each entry's contract says the map holds it. Built (#1268): `e.value <- y` in the body writes the value in place, through the module's `put_item m c y` at the walk's own cursor, and then the local `e`, so later reads see `y`. `put_item` keeps every key and slot (its `m` is `@keeps`), so the walk's cursor, its measure and its loan of `m` stand; the B+ tree map defines it (tests/std/btree_map_edges.pia), and a module without it gets a build-time error. The field is `value`, the entry's own, rather than the `e.val` written above. The loop's own invariants are checked before the cursor's, so `invariant valid m` covers the cursor's requirement once the body writes `m`.
- **Loans.** Built (#1268): the walk lends `m` until the loop ends, so the body may not assign `m` or pass it to an `inout` parameter that is not `@keeps`, as ADR 0103 rejects a write to a lender while its loan is live (tests/irgen/walk_loans.pia). A `@keeps` call, which proves it moves nothing, is allowed.
- **Key ranges.** `for e in m.[lo .. hi]` calls the same functions with the bounds after the container, `begin m lo hi`, `more m lo hi c` and so on, each bound evaluated once as the container's key type, so an ordered container walks a range with no view record (tests/verify/walks.pia). Open ends are built (#1275): a slice's missing end is 0 or `len xs` (tests/verify/open_ranges.pia), and a B+ tree walk with one bound passes it alone, as the module's `from lo` or `until hi` record, so the two overload apart; `m.[..]` walks `m`. A generic distinct type cannot cross a module yet, so the markers are records `{ at : k }`. B+ tree sets walk key ranges too.
- **The measure.** `left` may be a spec function: it appears only in the loop's `decreases`.
- **`retain` and `extend`** (tests/std/hash_map_retain.pia), for hash maps and sets. `retain m f` requires `f` to give keys that are the `same` one answer, and states `stored` after as `stored` before and `f`. An erase shifts later entries back, so one sweep can pass an entry by: `retain` sweeps until a sweep erases nothing, never more than once a slot. Its pass loop is a bounded `for`, because a `while` around a call of a function that takes a function cannot be encoded yet. `extend m src ?` grows `m` once to hold both, then inserts each entry of `src` that `m` lacks. It does not promise that a failure leaves `m` as it was: a failure leaves `m` valid with every key it had and some of `src`'s, and `Ok` states the union.

As built, step 2, set operators over hash sets and maps (tests/std/hash_set_ops.pia):

- **Walk forms, no view value** (Dean, 2026-12-03, on a card). `for x in a & b`, `a - b`, `a | b` and `a ^ b` call the module's walk functions with both containers and the operator's number, `begin a b 0` for `&`, 1 for `-`, 2 for `|` and 3 for `^`, as a key range passes its bounds. `extend s (a | b) ?` calls `extend s a b 2`. An operator is not a value: `let v = a & b` stays the prelude's `band`. First-class views wait for the verifier to read through a view to its lender, and replace these forms with no change to source written this way.
- **The cursor** runs over `a`'s slots and then `b`'s and stops at each element of the operation, probing the other set. `a | b` and `a ^ b` visit `b`'s elements that `a` lacks, so no element comes twice. `item`'s contract is the operation's model: `stored a x && stored b x` for `&`.
- **`|` in a loop header.** It is bitwise or there, as inside brackets, so `for x in a | b` needs no parentheses.
- **Loans.** As for walks, both operands are lent until the loop ends (#1268).
- **Maps** (tests/std/hash_map_ops.pia) take the operators by key. Where both maps have a key, `a & b` and `a | b` give `b`'s value, and `a - b` and `a ^ b` the value of the one map that has it. `extend m (a | b) ?` inserts `b`'s entries first, so a key `m` lacks gets the value the walk gives, and a key `m` has keeps its own, as `extend m src ?` does.

As built, step 3, records that hold a loan (tests/verify/loan_fields.pia, tests/irgen/loan_field_errors.pia, tests/modules/loan_fields.pia, tests/std/btree_loan_view.pia):

- **The field.** `src : borrowed c` holds a shared, read-only loan of a value the record does not own, which may be `@linear` or have a drop, as a B+ tree map is. Only plain `borrowed` is accepted on a field: a writable loan, a named lender and a spec field that holds a loan are errors. The record type lists the field as lent, beside its spec fields, and an interface keeps the word.
- **Building one borrows.** A literal `{ src = m; ... }` borrows `m`, a local, a parameter, a field of one or what another loan reads, rather than moving it, and the record is lent from `m` by ADR 0103's rule: while the record is used later, `m` cannot be assigned, moved, or passed `out`, `inout` (unless `@keeps`) or `mutable`. A function that returns one says `: borrowed(m) range_view t`, checked as any borrowed result.
- **No ownership.** A lent field makes its record neither linear nor gives it a drop, so a view is copied and dropped freely; a copy borrows from the same lenders, and a view built from another's field borrows from that view's lenders.
- **Reads.** `v.src` reads the lender: it may be read and passed to borrowed parameters, generic ones such as `Pia.Mem.BtreeMap.count v.src v.lo v.hi` included, and `let s = v.src` names a loan. Moving it out, assigning it or its buffers' elements, passing it `out`, `inout` or `mutable`, and taking it out with a pattern are errors that name the field as a loan.
- **What the verifier knows.** The record is scalarized as usual, so within a function its field is the lender's own value: `v.src.n = m.n` and the elements of `v.src.xs` are `m.xs`'s with no contract. Through a call, the caller knows what the callee's `ensures` says of `result.src`, field by field (`len result.src.xs = len m.xs` and each element); a record holding buffers has no whole-value equality a contract could state more briefly. Since the lender cannot change while the record is live, those facts last as long as the record does.
- `range_view` itself, and views returned from `Pia.Range`'s adaptors, build on this next.

As built, step 3, views that escape (tests/verify/range_views.pia, tests/irgen/range_view_errors.pia, tests/std/btree_range_view.pia):

- **The types.** `Pia.Range` (`import Pia.Range.Views`) holds three generic records: `range_view c k { src : borrowed c; lo : k; hi : k }`, `filter_view v f { inner : v; pred : f }` and `map_view v g { inner : v; func : g }`. It has no functions: IRGen builds and takes apart the records. Open-ended ranges and set operators as values are not views yet.
- **Escape.** `m.[lo .. hi]` over a named record whose module defines `begin m lo hi`, or `filter` and `map` stages over one or over a view value, generated as a value rather than as a walk's or a consumer's source, is built as the record: the range as a literal, so it borrows `m` by the rule for records that hold a loan, with `k` from `begin`'s bounds, and each stage around it with its function as a closure. A lambda's untyped parameter takes the entries' type (from `item`, or the map before it), so `filter (let (e) => ...)` needs no annotation; a lambda that reads a local lists it as a capture, since the closure outlives the line; a named function is wrapped in a lambda that calls it. The view is lent from `m` and from what its closures borrow.
- **Expansion.** Where a view value, a local or a field of one, is walked (`for x in v`, `for x in v |> filter q`) or consumed (`count`, `every`, `any`, `extend`), its type is read back, layer by layer, into hidden locals for `src`, `lo`, `hi` and each closure, and the pipeline `src.[lo .. hi] |> filter pred |> map func` is rebuilt with the stages written there after it, then generated as the inlined walk or consumer. A stage is a call of its closure's `apply`, no indirect call. So the loop, its invariant and its proof are the inlined one's, and within a function `v.src` is the container itself. A consumer's folded predicate captures the closures.
- **Functions.** A function may return a range view, `: borrowed(m) Pia.Range.range_view c k`, with `ensures result.lo = lo`, and take any view. A filtered or mapped view's type names its closure's type, which has no name to write, so such a view crosses a call only into a function generic over it, `(f : type where Function f t bool) (v : filter_view (range_view c k) f)`, which is proved once through `Function`. Returning one is the next note's.
- **Results (Dean, 2026-12-12, decision card: infer the type).** A function may return any view by writing its result as `view`, with what it is lent from: `let hot (m : map16 r) : borrowed(m) view = m.[10 .. 30] |> filter (let (e) => e.value > 2)`. Its type is the one its body builds, found as ADR 0044, step 7 finds a function-type result's: from the body when the function is generated, or by generating the body once before a call that comes first, and at each instance of a generic one. `view` is a name, not a keyword: a type named `view` in scope wins. Callers get the whole layered type, so `for e in hot m`, `let v = hot m in v |> count` and `hot m |> count` expand to the inlined loop (a call as a walk's or consumer's source is bound to a hidden local first), and `ensures` may name `result.lo`, `result.inner.hi` and so on. A view of a view parameter generic over its closure, `: borrowed(v) view`, is proved at each instance. A result `view` without a lender is refused, and so is a body that builds no view. Such a function cannot be exported: its importers see no body to take its type from, so `--emit=interface` and the module's own build refuse it in the interface, and say to export a function that walks or consumes the view, or returns a `range_view`, instead (tests/verify/view_results.pia, tests/irgen/view_result_export_errors.pia). A view parameter generic over a stage's closure without `where Function f t bool` is refused with what to add (tests/irgen/view_generic_errors.pia).
- **Not yet.** The laws as a theory and the `View` concept (section 5) are not built: a view's meaning is its expansion, which gives the same contract as the inlined loop.

As built, step 3, adaptors that keep state and `first` (tests/verify/range_adaptors.pia, tests/irgen/range_view_errors.pia, tests/std/btree_range_view.pia):

- **In place.** `take n`, `drop n`, `take_while p` and `enumerate` are stages like `filter` and `map`, recognised by IRGen where a pipeline is walked, consumed or used as a value; none is a prelude function. Each keeps its state in hidden locals bound before the loop and carried by it: take's and drop's count, with `n` evaluated once as a `usize` and the invariant count `<= n`; take_while's flag; enumerate's count, bound with the entry as the tuple `(i, e)` (ADR 0112), so `for (i, e) in v |> enumerate` takes it apart.
- **Early exit.** Pia has no `break`. take and take_while end the walk through the loop's condition, `#t < n && #w && more m c`: take counts each entry it passes, so the loop stops after the n-th, and take_while clears its flag at the first entry `p` rejects, which the body does not see.
- **Counts that cannot overflow.** enumerate's index has no bound of its own. It goes up after `advance`, through a flag set when an entry reaches the stage, so `i + left m c <= left m c0` holds with `c0` the cursor `begin` gave: each step's rise is paid for by the measure's fall, which the loop's `decreases` already proves. Past a take, the count is also at most the take's.
- **Consumers.** `count`, `any q` and `every q` over a pipeline with one of these stages are walks rather than calls of the module's `count_where`, `any` or `every`, which take one stateless predicate: `count` adds a hidden counting stage bounded as enumerate's index, so `m.[10 .. 30] |> take 2 |> count` is at most 2. `extend` refuses them. `v |> first` walks `v |> take 1` into a hidden `Pia.Core.Option.option` of the entries' type, which IRGen learns by generating the walk once in a function it throws away; the loop's invariant says the filters and take_whiles after the last map hold of what it holds. `first m` of a container with no range and no stages is still the module's own (the B+ tree's smallest key). Over a B+ tree range, `first` has no contract stated through `Pia.Mem.BtreeMap`'s model yet: what it proves is the loop's.
- **Escaping.** `Pia.Range` gains `take_view v { inner; n }`, `drop_view v { inner; n }`, `take_while_view v f { inner; pred }` and `enumerate_view v { inner }`, built by `genView` and peeled by `expandView` like the others; the state lives in the loop that expands them, not in the record.
- **Not yet.** `zip` needs two cursors walked in step, so its loop is not one container's walk; the laws and the `View` concept are as above.

As built, step 3, the View concept and laws (lib/Pia/Range.pia, interface `Laws`; tests/std/range_laws.pia, tests/std/range.pia, tests/verify/constraint_deduction.pia). Dean (2026-12-12): a view "should be built like a box of a concept which the compiler can optimise away". This is the concept and its laws; the box over it is the next step.

- **The concept.** `View v e`: `more x`, `item x` (requires `more x`), `step x` on an `inout mutable` view (requires `more x`), and the measure `left x`, with the model `rest` written as two requirements, `rest_len x` and `rest_at x i`, and the laws `more x = (rest_len x > 0)`, `item x = rest_at x 0`, `left x = rest_len x`, and step's postcondition `rest_len x = old (rest_len x) - 1` with every entry moved down one. A view is its own cursor: walking moves a mutable copy on.
- **The model type.** Pia has no `seq e`. A requirement that returns a slice, `rest : (x : v) -> [e]`, does not work: two calls of it are not known equal, so even `len (rest x) = len (rest x)` fails. So a sequence is its length and an index function, and each helper is a pair: `prefix_len`; `suffix_len` and `suffix_at`; `each`; and over a predicate, `kept p x i` (keep's length counted from entry i), `pick p x j i` (how far past i keep's entry j is) and `lead p x i` (the longest kept prefix), opaque, unfolded one entry at a time by `kept_at`, `pick_at` and `lead_at`, with induction lemmas over `shifted a b d` (b is a after d steps): `kept_shift`, `pick_shift`, `lead_shift`, `kept_skip`, `pick_skip` and `pick_within`. Counting from i, rather than to n, keeps `+ d` out of the shift lemmas, whose goals were slow with it.
- **The instances.** `filter_view`, `map_view`, `take_view`, `drop_view` and `take_while_view` meet View for any inner View, each law as the postconditions of its `more`, `item` and `step`, proved once (351 goals for the module, all generic); the use check at an instance proves the concept's laws from them cheaply. A filter's `more` and `item` walk a copy past the entries p rejects (`seek`); a drop's skip its first n (`skipped`), and its `step` sets n to 0. `range_view c k` meets View over any container that meets `Walk c k u e`: the walk protocol over a key range (`cursor`, `begin`, `more`, `item`), the range's model (`span`, `entry`) and `after m lo hi`, the low bound past the first entry, which a range view's `step` moves `lo` to; the container's functions are found by its record's module. The B+ tree's model of a range waits for its specs.
- **Consumers.** `count_view x = rest_len x`, `every_view q x` and `any_view q x` over `rest_at`, proved once over View. They are what a box of a View will call; a pipeline written in place, and a view value walked, is still the inlined loop, so `count` keeps its name for that.
- **Deduction from constraints.** `more (x : filter_view v f)` names no e, so it could not be called or meet View. A type parameter no argument deduces is now bound from a constraint whose other arguments are known: a requirement whose parameter types are known gives its result type (`View v e` with v known gives e from v's `item`; inside a generic, from the promised requirement), and `Function g a r` with g known gives a and r from g's `apply` (`deduceFromConstraints` in `src/irgen/IRGen.cpp`). Only one function that meets the requirement binds anything, and a candidate viable only through such a binding gives way to one the arguments alone make viable, so overloads that resolved before still do. An imported generic's call of a name its module also defines (`Pia.Range.rest_len x.inner`) still reaches the requirement its constraints promise.
- **Not yet.** `enumerate_view` holds no index, so it is not a View: its record needs one, and stepping it needs that index bounded by the view's measure, which the concept cannot state yet. A first consumer returning an option is not written. Box and erasure are step 4, below.

As built, step 4, views as boxes (src/irgen/Boxes.cpp, `rewriteViews`, `viewSource` and `expandView`; tests/std/view_box.pia, tests/std/Inputs/view_box_run.pia, tests/irgen/view_box_errors.pia, tests/irgen/view_box_size_errors.pia, tests/irgen/view_box_import_errors.pia). Dean (2026-12-12): "'view' should be built like a box of a concept which the compiler can optimise away". `view e` names `box (View e)`, ADR 0046's concept box over View with its second parameter bound to the entries' type.

- **The spelling.** `view e` as a parameter's, a field's, a slice's element's or a local's type is the box, `box_view_<e>`. A function's result written `: borrowed(m) view e` is still the view its body builds (step 2's inferred result), with `e` checked against the entries it gives; `view` with no `e` stays as it was. So within a module a returned view is erased into its callers' one loop, as before, and the box is made only where a value of an unknown view type is needed. A result through an interface is still refused: a real box there needs the box to keep its lender's loan, below.
- **The box.** One cache line: the descriptor's address, then the view's state inline. A view owns nothing, so the descriptor has no drop and the box no allocator; nothing empties one, so it is always full (an axiom of its theory), and no contract states its state. `widen v` boxes a value of any type that meets `View t e`, the use check at its instance; generic instances, such as `take_view upto`, are boxed too, spelled back from their instance names. `more`, `item` and `step` are the descriptor's entries. `step` takes the box `inout`: its entry walks the object in place in the line and the call gives the line's words back (`pia.inout` on `pia.box_call`, `pia.box_inout` on the thunk). Concepts may now list `let spec` requirements, model functions met by spec or ordinary functions: View's `left`, `rest_len` and `rest_at` are, and through a box they are the theory's functions, with no entry. `widen` says the box's model is the value's (`rest_len_of b = rest_len v`, every `rest_at`), so a caller that knows its view's rest knows the box's.
- **Erasure.** Where the verifier sees the `widen`, it proves which type the box holds, `holds_t`, and each call is to that type's entry by name (ADR 0046's direct calls), which LLVM inlines: no descriptor load and no indirect call. A walk over a box carries `holds_t` in its invariant (`erased_view_<e>_same`), so `for x in b` right after `let b = widen u` is direct too. Where the type is not known, a parameter, a slice's element or a field, the call goes through the descriptor.
- **Walks and consumers over a real box.** `for x in v` is a `while` over a copy of the box that calls `more`, `item` and `step` through it, measured by `left`, its facts from View's laws alone. `v |> count`, `every q` and `any q` call `count_view`, `every_view` and `any_view`, proved once over View, so `count` of a box is `rest_len v`. Stages after a box are refused: put them on the view before boxing it.
- **A requirement's own function.** An imported generic calls a requirement by its module's name when that module also defines one, as `Pia.Range.rest_len` for each adaptor; for a View whose type is defined elsewhere, the call now falls back to the function of the module that defines its argument's type, as ADL does for an unqualified call (`requirementCallee`).
- **Size.** A view too large for the line is an error that names its size and says to capture less; boxing one with an allocator, `box_in`, is not built for views.
- **Not yet.** A `borrowed` field, as every `range_view`'s `src`, would be stored as its lender's address in the box, since a container's record can be wider than the line. The layout does not do that yet, and a box's words would hide the loan, so boxing a view that holds a loan is refused with that reason. It needs: the pack to store the lender's address for a lent field and each entry to load the record through it; the box to carry its lenders' loans, as a record with a `borrowed` field does; and `widen`'s result lent from them. Until then a view over a container is not boxed, and B+ tree views wait on that and on the B+ tree's `Walk` (#1217). Exporting a view result as a real box, and the opt-in `@inline` export that ships its body, wait on the same.

## Consequences

- Ranges, walks and set algebra reuse ADR 0103's loan rule, so no view or walk outlives a write that moves entries.
- No operator allocates, so none can fail; building a result is always one explicit `extend ... ?`.
- `for` gains a concept. Today's `for i in lo .. hi` meets it, so existing loops do not change.
