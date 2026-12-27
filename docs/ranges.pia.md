# Ranges: a sensor log, walked and proved

A Pia key range is a window onto an ordered container, `log.[t0 .. t1]`.
You can walk it, pipe it through adaptors, fold it, zip it with another,
return it from a function, box it as a view of any type, combine sets with
`&`, `|`, `-` and `^`, and move it to another map. Each of these
is a loop that the verifier proves where it is written, so a filter's test
holds of every entry that passes it, and a count is at most the size of the
range. Nothing here allocates unless the code says so, and nothing that can
run out of memory is hidden.

This page is a literate Pia file,
[`docs/ranges.pia.md`](https://github.com/pia-language/pia-lang/blob/main/docs/ranges.pia.md).
Its `pia` blocks are one program, which the test suite proves on every
change. The other code blocks are checked against real `piac` output. The
design is [ADR 0105](adr/0105-ranges-walks-and-set-operators.md).

## A log keyed by minute

The running example is a sensor log: one reading, a byte, for each minute of
the day, held in the library's B+ tree map. The program imports the map's
modules and `Pia.Range`, whose views are what a range becomes when it is
kept as a value:

```pia
import Pia.Core.Order.Ops
import Pia.Core.Option.Optional
import Pia.Mem.Alloc.Allocators
import Pia.Mem.Release.Releases
import Pia.Mem.Map.Maps
import Pia.Mem.Blocks.Protocol
import Pia.Mem.Pool.Pools
import Pia.Mem.Slab.Slabs
import Pia.Sys.Pages.Pages
import Pia.Mem.Heap.Heaps
import Pia.Mem.Rows.RowStore
import Pia.Math.Cost.Scan
import Pia.Mem.OptRows.OptRowStore
import Pia.Mem.Cells.CellStore
import Pia.Mem.BtreePools.BtreePoolStore
import Pia.Mem.Btree.Btrees
import Pia.Mem.BtreeSplit.Splits
import Pia.Mem.BtreeGrow.Grows
import Pia.Mem.BtreeInsert.Inserts
import Pia.Mem.BtreeRebalance.Rebalances
import Pia.Mem.BtreeInner.Inners
import Pia.Mem.BtreeErase.Erases
import Pia.Mem.BtreeWalk.Walks
import Pia.Mem.BtreeRange.Ranges
import Pia.Mem.BtreeNodes.BtreeNodeKernels
import Pia.Mem.BtreeNodeGrow.BtreeNodeGrows
import Pia.Mem.BtreeNodePair.BtreeNodePairs
import Pia.Mem.BtreeNodeInsert.BtreeNodeInserts
import Pia.Mem.BtreeNodeRebalance.BtreeNodeRebalances
import Pia.Mem.BtreeNodeInner.BtreeNodeInners
import Pia.Mem.BtreeNodeErase.BtreeNodeErases
import Pia.Mem.BtreeNodeWalk.BtreeNodeWalks
import Pia.Mem.BtreeNodeRange.BtreeNodeRanges
import Pia.Mem.Never.Nevers
import Pia.Mem.BtreeMap.BtreeMaps
import Pia.Range.Views
import Pia.Range.Laws
import Pia.Exec.Fork
```

A program that uses the library is proved against the library's
interfaces, never its bodies. `piac --emit=interface` writes each one from
the source, without proving it again; the library's own build has proved
it:

```console
$ piac --emit=interface -o . lib/Pia/Core/Order.pia
$ piac --emit=interface -o . lib/Pia/Core/Option.pia
$ piac --emit=interface -o . lib/Pia/Mem/Alloc.pia
$ piac --emit=interface -o . lib/Pia/Mem/Release.pia
$ piac --emit=interface -o . lib/Pia/Mem/Map.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Theory/Assoc.pia
$ piac --emit=interface -o . lib/Pia/Mem/Blocks.pia
$ piac --emit=interface -o . lib/Pia/Mem/Pool.pia
$ piac --emit=interface -o . lib/Pia/Mem/Slab.pia
$ piac --emit=interface -o . lib/Pia/Sys/Gen/arm64_macos.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Pages.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Spans.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Tiers.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Heap.pia
$ piac --emit=interface -o . lib/Pia/Math/Cost.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Rows.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/OptRows.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Cells.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreePools.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Btree.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeSplit.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeGrow.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeInsert.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeRebalance.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeInner.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeErase.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeWalk.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeRange.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodes.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeGrow.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodePair.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeInsert.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeRebalance.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeInner.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeErase.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeWalk.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeNodeRange.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Never.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Theory/Sorted.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/BtreeMap.pia
$ piac --emit=interface -o . lib/Pia/Range.pia
$ piac --emit=interface -o . lib/Pia/Exec.pia
```

A B+ tree map takes the allocator of each of its pools as a type, so its
full type is long. Type aliases with parameters
([ADR 0131](adr/0131-type-aliases-with-parameters.md)) give it a short name.
`on t r` is the default heap for values of `t` in region `r`, `btree k v r`
is a map from `k` to `v` on those heaps, and `log_map r` is the sensor log.
`minutes r` is a set of minutes, for the set operators further down. An
alias makes no new type: a `log_map r` is a `btree_map`, and costs no goal
and no code.

```pia
let on (t : type) (r : region) = Pia.Mem.Heap.typed t r
let btree (k : type) (v : type) (r : region) =
  Pia.Mem.BtreeMap.btree_map k v (on k r) (on v r) (on u32 r) (on usize r) (on bool r) r
let bset (k : type) (r : region) =
  Pia.Mem.BtreeMap.btree_set k (on k r) (on u32 r) (on usize r) (on bool r) r
let log_map (r : region) = btree u16 u8 r
let minutes (r : region) = bset u16 r
```

## Walking a window

`for e in log.[t0 .. t1]` visits the entries whose keys are from `t0` up to
but not including `t1`, in order. Each `e` has a `key` and a `value`. The
verifier knows that the key is inside the window and that the map holds that
value for it, so the two `assert`s below are proved, not checked at run
time. The walk ends because its cursor moves forward through a finite map;
there is no index to get wrong.

`valid log` and `holds_value log ...` are the map module's own functions,
`Pia.Mem.BtreeMap.valid` and `Pia.Mem.BtreeMap.holds_value`. A call names
them without their module because their first argument is a map: when no
function of that name in scope takes it, piac looks in the module that
defines the argument's type, as it does for a walk.

```pia
let peak (r : region) (log : log_map r) (t0 : u16) (t1 : u16) : u8
  requires valid log
= let top : mutable u8 = 0 in
  for e in log.[t0 .. t1] do
    assert t0 <= e.key && e.key < t1;
    assert holds_value log e.key e.value;
    if e.value > top then top <- e.value
  done;
  top
```

## Pipelines

`|>` passes a range through adaptors and ends in a consumer. `filter p`
keeps the entries that `p` accepts, `take n` keeps the first `n`,
`enumerate` numbers them, and `count` and `first` consume them. A lambda's
untyped parameter takes the entries' type. None of this builds a list: the
pipeline is one loop over the window, with each stage folded into it.

```pia
let busy (r : region) (log : log_map r) (t0 : u16) (t1 : u16) : usize
  requires valid log
= log.[t0 .. t1] |> filter (let (e) => e.value > 200) |> count
```

A count after `take 3` is at most 3, and the verifier knows it, so the
result fits `int{0..3}` with no check. The walk also stops after the third
entry that passes the filter.

```pia
let first_three (r : region) (log : log_map r) (t0 : u16) (t1 : u16) : int{0..3}
  requires valid log
= log.[t0 .. t1] |> filter (let (e) => e.value > 200) |> take 3 |> count
```

`enumerate` pairs each entry with its position. The position stays below the
number of entries the walk can still visit, so it cannot overflow:

```pia
let readings (r : region) (log : log_map r) : usize
  requires valid log
= let last : mutable usize = 0 in
  for (i, e) in log.[0 .. 1440] |> enumerate do
    last <- i + 1
  done;
  last
```

`first` gives the first entry that passes the stages, as `Some e`, or
`None`. A filter before it holds of the entry it gives:

```pia
let first_alarm (r : region) (log : log_map r) (t0 : u16) (t1 : u16) : u16
  requires valid log
= match log.[t0 .. t1] |> filter (let (e) => e.value > 200) |> first with
  | Some e -> (assert e.value > 200; e.key)
  | None -> t1
```

`fold` combines the entries in key order with their type's monoid, from
`Pia.Exec.Fork`. Here `total` is a sum of readings that saturates instead of
wrapping, so `combine` is defined everywhere and its laws hold: piac checks
that `total` meets `Monoid` before it folds with it. The result is the
map's own spec of the fold, `fold_inside`, so a caller can reason about the
sum without a loop invariant:

```pia
let total = type u32

let combine (a : total) (b : total) : total
  ensures u32 result = (if u32 a > max u32 - u32 b then max u32 else u32 a + u32 b)
= total (u32 a +| u32 b)

let empty : total = total 0

let level (e : Pia.Mem.Map.entry u16 u8) : total = let y : u32 = e.value in total y

let window_sum (r : region) (log : log_map r) (t0 : u16) (t1 : u16) : total
  requires valid log
  ensures result = Pia.Mem.BtreeMap.fold_inside log t0 t1 level
= log.[t0 .. t1] |> map level |> fold
```

## A view that escapes

A pipeline can also be a value: bound with `let`, passed, or returned. A
function that returns one writes its result type as `view`, with what the
view borrows: `: borrowed(log) view`. Its type is the one its body builds,
which names the filter's closure. While the view is alive the log is lent to
it, so nothing can change the log under it. The caller walks or counts the
view, and piac builds the same loop as if the pipeline were written there,
so the same facts are proved.

```pia
let alarms (r : region) (log : log_map r) (t0 : u16) (t1 : u16) : borrowed(log) view
  requires valid log
  ensures result.inner.lo = t0 && result.inner.hi = t1
= log.[t0 .. t1] |> filter (let (e) => e.value > 200)

let working_hours (r : region) (log : log_map r) : usize
  requires valid log
= let v = alarms log 480 1020 in
  for e in v do
    assert e.value > 200
  done;
  v |> count
```

## Two windows side by side

`zip` walks two views in step, pairing their entries, and stops when either
one ends. Here it compares each minute of an hour with the same minute of
the hour after, and counts the minutes where the reading rose. The log is
lent to both windows at once, which is fine, since neither writes it:

```pia
let reading = Pia.Mem.Map.entry u16 u8

let rises (r : region) (log : log_map r) (t0 : int{0..1300}) : usize
  requires valid log
= log.[t0 .. t0 + 60] |> zip log.[t0 + 60 .. t0 + 120]
    |> filter (let (p) => let (a, b) = p in b.value > a.value)
    |> count
```

A zip walks two cursors at once, so piac does not inline it into a single
walk of one container. Its loop goes through the `View` concept's `more`,
`item` and `step` instead, and its count is proved from the laws, which
`Pia.Range` proves once for any two views: a zip has as many entries as the
shorter of the two.

## A view of any type

A view's type names every stage that built it. A function that should take
*any* view of some entries, whatever built it, takes a `view e`. This is a
box over the `View` concept at the entries' type, `e`. `widen` puts a view
in a box. Where the `widen` is in sight, every call through the box is a
direct call, so the box costs nothing. Elsewhere each call through the box
is one indirect call.

A zip's entries are pairs, so a boxed zip is a `view (e, f)`. The box holds
each window's map by address, with its bounds, so two windows fit in the
box's cache line and boxing them allocates nothing. (A view too large for
the line lives in a block from the heap instead, and then `widen v?` returns
the allocator's error rather than hiding it.)

```pia
let counted (v : view (reading, reading)) : usize
  requires ok v
  ensures result = rest_len v
= v |> count

let hour_pairs (r : region) (log : log_map r) (t0 : int{0..1300}) : usize
  requires valid log
= let z = log.[t0 .. t0 + 60] |> zip log.[t0 + 60 .. t0 + 120] in
  counted (widen z)
```

`counted` knows nothing about B+ trees. Its contract comes from `View`'s
laws alone, and `rest_len` of the box is the rest of the zip inside it.

## Set operators

Two sensors record the minutes they raised an alarm, as sets. `a & b` is
the minutes both raised one, `a | b` the minutes either did, `a - b` the
minutes only `a` did, and `a ^ b` the minutes exactly one did. Walked, an
operator is one merge of the two trees, in order, with no set built:

```pia
let together (r : region) (a : minutes r) (b : minutes r) : usize
  requires valid a && valid b
= let n : mutable usize = 0 in
  for k in a & b invariant n <= 1440 do
    assert holds a k && holds b k;
    n <- (if n < 1440 then n + 1 else n)
  done;
  n
```

`extend s (a & b) ?` inserts the result into another set. Inserting can run
out of memory, so `extend` returns a `result` and `?` passes an error on.
The contract says what `s` holds when it succeeds:

```pia
let both_into (r : region) (s : inout mutable minutes r) (a : borrowed minutes r) (b : borrowed minutes r) : result unit Pia.Mem.Alloc.oom
  requires valid s && valid a && valid b
  ensures valid s
  ensures (match result with
           | Ok -> forall (z : u16). holds a z && holds b z ==> holds s z
           | Err _ -> true)
= extend s (a & b) ?;
  Ok ()
```

Use `|` instead and claim the same thing, that every minute in `s` is in
both sets, and the verifier says no. This version is added to the page's
program as `either.pia` and proved on its own:

<!-- example: either.pia -->
<!-- continues: page -->
<!-- expect: fail -->
<!-- flags: --iface-path=. --verify-only=either -->
```ocaml
let either (r : region) (s : inout mutable minutes r) (a : borrowed minutes r) (b : borrowed minutes r) : result unit Pia.Mem.Alloc.oom
  requires valid s && valid a && valid b
  ensures valid s
  ensures (match result with
           | Ok -> forall (z : u16). holds s z ==> holds a z && holds b z
           | Err _ -> true)
= extend s (a | b) ?;
  Ok ()
```

The counterexample is a minute `z` that `s` holds and `b` does not: one
`s` held before the call, or one `a | b` put there from `a` alone. Which
minute the solver picks, and so whether `a` holds it, can differ from run to
run:

```console
$ piac --verify --iface-path=. --verify-only=either either.pia
...
either.pia:{{[0-9]+}}:3: failed: the postcondition holds
  counterexample: z = {{[0-9]+}}, holds s z = true, holds a z = {{(true|false)}}, holds b z = false, and {{[0-9]+}} fields only opaque functions read
...
2 proved, 1 failed, 0 skipped
```

## Moving old readings out

At the end of a day the readings before a cutoff go to a cold map.
`log.[0 .. cutoff] ~> cold` moves them: every key in the window leaves `log`
for `cold`, and the rest of both maps stays. A move cannot fail, because
`reserve cold n ?` first makes room in `cold` for `n` more entries, and `n`
is the window's count. If there is no room to be had, `reserve` gives an
error and nothing has moved:

```pia
let archive (r : region) (log : inout mutable log_map r) (cold : inout mutable log_map r) (cutoff : u16) : result unit Pia.Mem.Alloc.oom
  requires valid log && valid cold
  ensures valid log && valid cold
  ensures (match result with
           | Ok -> forall (z : u16). holds log z ==> cutoff <= z
           | Err _ -> forall (z : u16). holds log z = holds (old log) z)
= let n = log.[0 .. cutoff] |> count in
  reserve cold n ?;
  log.[0 .. cutoff] ~> cold;
  Ok ()
```

`splice log.[0 .. cutoff] cold ?` does both steps. Its contract is exact:
on success `log` holds just its keys from the cutoff on and `cold` gains
just the keys before it, and on failure neither map's keys have changed.

```pia
let spill (r : region) (log : inout mutable log_map r) (cold : inout mutable log_map r) (cutoff : u16) : result unit Pia.Mem.Alloc.oom
  requires valid log && valid cold
  ensures valid log && valid cold
  ensures (match result with
           | Ok -> (forall (z : u16). holds log z = (holds (old log) z && cutoff <= z))
                   && (forall (z : u16). holds cold z = (holds (old cold) z || (holds (old log) z && z < cutoff)))
           | Err _ -> (forall (z : u16). holds log z = holds (old log) z)
                      && (forall (z : u16). holds cold z = holds (old cold) z))
= splice log.[0 .. cutoff] cold ?;
  Ok ()
```

## Writing through a walk

A walk over a mutable map can write each entry's value in place,
`e.value <- y`. No key moves, so the walk goes on over the same keys, and
the entry reads back what was written. Here a sensor's spikes are clamped:

```pia
let clamp (r : region) (log : inout mutable log_map r) (t0 : u16) (t1 : u16) : unit
  requires valid log
  ensures valid log
= for e in log.[t0 .. t1] invariant valid log do
    if e.value > 250 then e.value <- 250;
    assert e.value <= 250
  done
```

While the loop runs, the walk borrows the log. Writing a value is allowed,
since it moves nothing, but erasing a key could move the entries the walk
is about to visit, so it is an error, not a bug found in testing:

<!-- example: loaned.pia -->
<!-- continues: page -->
<!-- expect: fail -->
<!-- flags: --iface-path=. --verify-only=loaned -->
```ocaml
let loaned (r : region) (log : inout mutable log_map r) : unit
  requires valid log
= for e in log.[0 .. 60] do
    let _ = erase log e.key in ()
  done
```

```console
$ piac --verify --iface-path=. --verify-only=loaned loaned.pia
loaned.pia:{{[0-9]+}}:19: error: 'log' is lent to the walk at {{[0-9]+}}:12, so it cannot be passed to 'Pia.Mem.BtreeMap.erase<u16, u8, Pia.Mem.Heap.typed<u16>, Pia.Mem.Heap.typed<u8>, Pia.Mem.Heap.typed<u32>, Pia.Mem.Heap.typed<usize>, Pia.Mem.Heap.typed<bool>>', whose 'm' is not '@keeps' and so may move what it lent, inside it; a walk lends its container until the loop ends
      let _ = erase log e.key in ()
                    ^
```

To erase the keys of a window, move them out with `~>` or `splice`, or
collect them first and erase them after the loop.

## Proving the page

The page uses the map at `u16` keys and `u8` values, so piac makes an
instance of the map's code at those types. That instance is proved by the
library's own tests (`tests/std/btree_map_edges.pia`), and the B+ tree is
costly to prove, so here `--verify-only` proves only this page's functions,
in under a minute:

```console
$ piac --verify --iface-path=. --verify-only=ranges.pia.md ranges.pia.md
...
{{[0-9]+}} proved, 0 failed, 0 skipped
```
