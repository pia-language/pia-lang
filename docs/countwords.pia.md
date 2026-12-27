# Count-words: owned strings in a proved hash map

Ben Hoyt's [count-words](https://benhoyt.com/writings/count-words/) problem
reads text on standard input, splits it into words at spaces and newlines,
lowercases them, counts each word and prints every word with its count, most
frequent first. It is small, but it needs most of what a real program needs:
reading input in pieces, strings that own their bytes, a hash map keyed by
them that grows as it goes, a sort, buffered output, and memory that is given
back.

This page is that program in Pia, proved. It is a literate Pia file,
[`docs/countwords.pia.md`](https://github.com/pia-language/pia-lang/blob/main/docs/countwords.pia.md).
Its `pia` blocks are one module, which the test suite proves on every change,
and which [`bench/countwords`](https://github.com/pia-language/pia-lang/tree/main/bench/countwords)
builds and times against Ben Hoyt's C, C++ and Rust programs. The other code
blocks are checked against real `piac` output.

## How it compares

On the King James Bible ten times over (43 MB, 32,187 distinct words), on a
4-core Intel Xeon at 2.3 GHz, built with `bazel build -c opt`:

| Program | Median (s) | Peak memory (MiB) | Clean build (s) | Rebuild (s) |
| --- | ---: | ---: | ---: | ---: |
| Pia | 0.291 | 12.4 | 458.11 | 90.53 |
| C, optimized | 0.172 | 6.2 | 0.16 | 0.16 |
| C++, optimized | 0.182 | 4.4 | 0.94 | 0.94 |
| Rust, optimized | 0.247 | 6.0 | 1.32 | 1.32 |
| Rust, simple | 0.545 | 6.0 | | |

Pia is 1.7 times slower than optimized C, 1.2 times slower than optimized
Rust, and about twice as fast as the simple programs. It does more work than
the optimized C and C++, never less: it frees everything it allocates, its
map starts with room for one entry and grows, and every allocation and read
can fail and is handled. The gap is the map's probing and key compares
([#1460](https://github.com/pia-language/pia-lang/issues/1460)).

Nearly all of the clean build is proving the library the program imports:
`Pia.Mem.HashMap` takes 198 s and `Pia.Mem.Heap` 136 s. The library is proved
once per change to it, not once per program, and this page's own module takes
15.5 s, or 10.0 s with its proofs cached.
[bench/countwords/README.md](https://github.com/pia-language/pia-lang/blob/main/bench/countwords/README.md)
has every number, how they were measured, and where the time goes;
[build times](build-times.md#count-words) splits the build into its stages.

## The module

The program is a module whose one exported function, `cw_main`, a C `main`
calls. Its imports name the library's interfaces: the dense hash map, owned
strings, the page heap they live on, POSIX reads and writes, and a heap sort.

```pia
module CountWords : Api

import Pia.Core.Order.Ops
import Pia.Core.Option.Optional
import Pia.Core.Hash.Hash
import Pia.Mem.Alloc.Allocators
import Pia.Mem.Map.Maps
import Pia.Mem.Blocks.Protocol
import Pia.Mem.Pool.Pools
import Pia.Mem.Release.Releases
import Pia.Mem.Capacity.Capacities
import Pia.Mem.Slab.Slabs
import Pia.Sys.Pages.Pages
import Pia.Mem.Heap.Heaps
import Pia.Math.Cost.Scan
import Pia.Mem.HashMap.HashMaps
import Pia.Mem.Keyed.Keys
import Pia.Mem.HashKeyed.ByKey
import Pia.Text.String.Strings
import Pia.Sys.Posix.Posix
import Pia.Fn.Laws
import Pia.Core.Algo.Permutation.Permutation
import Pia.Core.Algo.Sort.Sort
import Pia.Core.Algo.Heap.Heap

interface Api @abi(c) = sig
  let cw_main : (u : i32) -> i32
end
```


A program that uses the library is proved against the library's interfaces,
never its bodies. `piac --emit=interface` writes each one from its source
without proving it again; the library's own build has proved it:

```console
$ piac --emit=interface -o . lib/Pia/Core/Order.pia
$ piac --emit=interface -o . lib/Pia/Core/Option.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Core/Hash.pia
$ piac --emit=interface -o . lib/Pia/Mem/Alloc.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Release.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Map.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Theory/Assoc.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Theory/Sorted.pia
$ piac --emit=interface -o . lib/Pia/Mem/Blocks.pia
$ piac --emit=interface -o . lib/Pia/Mem/Pool.pia
$ piac --emit=interface -o . lib/Pia/Mem/Capacity.pia
$ piac --emit=interface -o . lib/Pia/Mem/Slab.pia
$ piac --emit=interface -o . lib/Pia/Sys/Gen/arm64_macos.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Sys/Pages.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Spans.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Tiers.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Heap.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Math/Cost.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/HashMap.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/Keyed.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Mem/HashKeyed.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Text/String.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Fn.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Core/Algo/Permutation.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Core/Algo/Sort.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Core/Algo/Heap.pia
```


## A map of owned strings

The counts live in a `Pia.Mem.HashMap.flat_hash_map` keyed by
`Pia.Text.String.string`, a 32-byte string that keeps up to 30 bytes inline
and owns a heap buffer past that. Each of the map's buffers (keys, counts and
the probe tags) comes from its own `Pia.Mem.Heap`, taken once when the map is
made. The map is not presized: `with_capacity ... 1` starts it with one entry,
as the Rust program's `HashMap::new` does.

```pia
(* Word counts keyed by owned strings, each element type on its own heap. *)
let counts = let (r : region) => Pia.Mem.HashMap.flat_hash_map (Pia.Text.String.string r) u64 (Pia.Mem.Heap.typed (Pia.Text.String.string r) r) (Pia.Mem.Heap.typed u64 r) (Pia.Mem.Heap.typed u8 r) r

(* An empty map on fresh heaps, with room for one entry: not presized. *)
let made (r : region) (sp : borrowed inout mutable Pia.Sys.Pages.space r) : result (counts r) Pia.Mem.Alloc.oom
  ensures (match result with | Ok m -> Pia.Mem.HashMap.valid m | Err _ -> true)
= match Pia.Mem.Heap.make sp 4096 1024 256 16 with
  | Err e -> Err e
  | Ok hk ->
  match Pia.Mem.Heap.make sp 4096 1024 256 16 with
  | Err e -> (Pia.Mem.Heap.close hk; Err e)
  | Ok hv ->
  match Pia.Mem.Heap.make sp 4096 1024 256 16 with
  | Err e -> (Pia.Mem.Heap.close hk; Pia.Mem.Heap.close hv; Err e)
  | Ok hg ->
  let km : Pia.Mem.Heap.typed (Pia.Text.String.string r) r = Pia.Mem.Heap.of_heap<Pia.Text.String.string r> hk in
  let vm : Pia.Mem.Heap.typed u64 r = Pia.Mem.Heap.of_heap<u64> hv in
  let gm : Pia.Mem.Heap.typed u8 r = Pia.Mem.Heap.of_heap<u8> hg in
  Pia.Mem.HashMap.with_capacity<Pia.Text.String.string r, u64> km vm gm 1
```


A word arrives as a slice of the input buffer. `insert_by` looks it up by
those bytes, so a word the map holds already costs no copy; only its first
sighting copies it into an owned string. Either way it returns the word's
spot, and a later sighting bumps the count through it with no second search.
The map moves its owned keys, so the strings are never copied again, and
`free` gives each one back.

```pia
(* Counts the word b: copies it into an owned string on its first
   sighting only, and bumps its count through the spot otherwise. *)
let seen (r : region) (m : inout mutable counts r) (b : [u8]) : bool
  requires Pia.Mem.HashMap.valid m
  ensures Pia.Mem.HashMap.valid m
= match Pia.Mem.HashKeyed.insert_by m b 1 with
  | Err _ -> false
  | Ok spot ->
    let e, inserted = spot in
    (if inserted then () else Pia.Mem.HashKeyed.put_at_by m b e (Pia.Mem.HashKeyed.read_by m b e.at +| 1));
    true
```


## Words in a chunk

Each chunk is lowercased in place, and its words are the runs of bytes above
`' '`, as in the C and C++ programs. The loops state their measures, so the
prover checks they end, and every index is proved in bounds from the loop
conditions; none of them is checked at run time.

```pia
(* Lowercases the ASCII letters of buf.[0 .. n] in place. *)
let lower (buf : inout mutable [u8]) (n : usize) : unit
  requires n <= len buf
  ensures len buf = old (len buf)
= for j in 0 .. n do
    let d = buf.[j] in
    if d >= 65 && d <= 90 then buf.[j] <- d + 32 else ()
  done

(* The end of the word at buf.[i ..] below n: the first byte at or after i
   that is ' ' or below, or n. *)
let word_end (buf : [u8]) (i : usize) (n : usize) : usize
  requires i < n && n <= len buf
  ensures i < result && result <= n
= let j : mutable usize = i + 1 in
  while j < n && buf.[j] > 32
    invariant i < j && j <= n
    decreases n - j
  do
    j <- j + 1
  done;
  j

(* Counts the words of buf.[0 .. n]. *)
let words (r : region) (m : inout mutable counts r) (buf : [u8]) (n : usize) : bool
  requires Pia.Mem.HashMap.valid m && n <= len buf
  ensures Pia.Mem.HashMap.valid m
= let i : mutable usize = 0 in
  let ok : mutable bool = true in
  while i < n
    invariant Pia.Mem.HashMap.valid m && i <= n
    decreases n - i
  do
    if buf.[i] <= 32 then i <- i + 1
    else
      (let e = word_end buf i n in
       (if seen m buf.[i .. e] then () else ok <- false);
       i <- e)
  done;
  ok
```


`flush` writes a buffer to standard output, all of it, retrying short writes:

```pia
(* Writes o.[0 .. n] to stdout, all of it, or says it could not. *)
let flush (o : [u8]) (n : usize) : bool
  requires n <= len o
= let done_ : mutable usize = 0 in
  let ok : mutable bool = true in
  while ok && done_ < n
    invariant done_ <= n
    decreases n - done_ + (if ok then 1 else 0)
  do
    let w = Pia.Sys.Posix.write 1 o.[done_ .. n] (n - done_) in
    if w <= 0 then ok <- false else done_ <- done_ + w
  done;
  ok
```


## Reading the input

Standard input is read in 64 KiB chunks, as the optimized programs do. A
word that runs off the end of a chunk is carried to the front of the buffer,
and the next read fills the rest. The loop's measure is a count of reads
below 2^48, so it ends even on an input that never does.

```pia
(* Writes v's decimal digits at o.[pos ..], and gives the position after. *)
let decimal (o : inout mutable [u8]) (pos : usize) (v : u64) : usize
  requires pos + 20 <= len o
  ensures pos < result && result <= pos + 20
= let t : mutable [u8; 20] = zeros in
  let k : mutable int{0..20} = 0 in
  let x : mutable u64 = v in
  while (k = 0 || x > 0) && k < 20
    invariant k <= 20
    decreases 20 - k
  do
    t.[k] <- 48 + x % 10;
    x <- x / 10;
    k <- k + 1
  done;
  let j : mutable int{0..20} = 0 in
  while j < k
    invariant j <= k
    decreases k - j
  do
    o.[pos + j] <- t.[k - 1 - j];
    j <- j + 1
  done;
  pos + k

(* Where the word after a chunk's last space begins: one past the last
   byte of buf.[0 .. n] that is ' ' or below, or 0 when there is none. *)
let last_space (buf : [u8]) (n : usize) : usize
  requires n <= len buf
  ensures result <= n
= let j : mutable usize = n in
  while j > 0 && buf.[j - 1] > 32
    invariant j <= n
    decreases j
  do
    j <- j - 1
  done;
  j

(* Moves buf.[from .. upto] down to buf.[0 ..]: the word a chunk ends in,
   carried to the next. *)
let carry (buf : inout mutable [u8]) (from : usize) (upto : usize) : unit
  requires from <= upto && upto <= len buf
  ensures len buf = old (len buf)
= for j in 0 .. upto - from do
    buf.[j] <- buf.[from + j]
  done

(* Reads stdin to its end in 64 KiB chunks and counts its words. *)
let count_input (r : region) (m : inout mutable counts r) : bool
  requires Pia.Mem.HashMap.valid m
  ensures Pia.Mem.HashMap.valid m
= let buf : mutable [u8; 65536] = zeros in
  let off : mutable int{0..65535} = 0 in
  let ok : mutable bool = true in
  let going : mutable bool = true in
  let reads : mutable u64 = 0 in
  while going && reads < 281474976710656
    invariant Pia.Mem.HashMap.valid m
    decreases 281474976710656 - reads
  do
    reads <- reads + 1;
    let room : usize = 65536usize - off in
    let got = Pia.Sys.Posix.read 0 buf.[off .. 65536] room in
    if got < 0 then (ok <- false; going <- false)
    else if got = 0 then
      ((if off > 0 then (lower buf off; if words m buf off then () else ok <- false) else ());
       going <- false)
    else
      (let total : usize = off + got in
       lower buf.[off .. total] (total - off);
       let s = last_space buf total in
       if s = 0 then
         ((if words m buf total then () else ok <- false); off <- 0)
       else
         ((if words m buf s then () else ok <- false);
          carry buf s total;
          off <- total - s))
  done;
  ok && going = false
```


## Most frequent first

The entries are gathered as `count << 32 | slot` into a lease from a fresh
heap, sorted with `Pia.Core.Algo.Heap.sort` (whose contract says the result
is a sorted permutation of its input), and printed through a 64 KiB buffer.
`decimal`, above, writes a count's digits.

```pia
(* The map's entries as count << 32 | slot, one per entry, in dst. *)
let gather (r : region) (m : borrowed counts r) (dst : inout mutable [u64]) : usize
  requires Pia.Mem.HashMap.valid m
  ensures result <= len dst && len dst = old (len dst)
= let c : mutable usize = Pia.Mem.HashMap.begin m in
  let j : mutable usize = 0 in
  while Pia.Mem.HashMap.more m c && j < len dst
    invariant Pia.Mem.HashMap.cursor m c && j <= len dst
    decreases Pia.Mem.HashMap.left m c
  do
    (if c < 4294967296 && c < len m.vals.slot then
       (let n = m.vals.slot.[c] in
        let n32 : u64 = if n < 4294967295 then n else 4294967295 in
        dst.[j] <- n32 * 4294967296 + c;
        j <- j + 1)
     else ());
    c <- Pia.Mem.HashMap.advance m c
  done;
  j

(* Most frequent first; equal counts in slot order, which no reference fixes. *)
let later (a : u64) (b : u64) : bool = a > b

(* Puts "word n\n" for the word s at o.[pos ..], flushing o first when it
   is too full, and gives the new position, or 65537 when a write failed. *)
let put_entry (r : region) (o : inout mutable [u8]) (pos : usize) (s : Pia.Text.String.string r) (n : u64) : usize
  requires pos <= len o && len o = 65536
  ensures len o = 65536 && (result <= 65536 || result = 65537)
= let w = Pia.Text.String.view s in
  let at : mutable usize = pos in
  let ok : mutable bool = true in
  (if at + len w + 22 > 65536 then (if flush o at then at <- 0 else ok <- false) else ());
  (if ok && len w + 22 > 65536 then
     (let k = Pia.Sys.Posix.write 1 w (len w) in if k = len w then () else ok <- false)
   else if ok then
     (for t in 0 .. len w invariant at + len w + 22 <= 65536 do o.[at + t] <- w.[t] done;
      at <- at + len w)
   else ());
  if ok && at + 22 <= 65536 then
    (o.[at] <- 32;
     let after = decimal o (at + 1) n in
     o.[after] <- 10;
     after + 1)
  else 65537

(* Prints "word count" for each packed entry of ps.[0 .. n]. *)
let print (r : region) (m : borrowed counts r) (ps : [u64]) (n : usize) : bool
  requires Pia.Mem.HashMap.valid m && n <= len ps
  with Pia.Mem.HashMap.freed_at
= let o : mutable [u8; 65536] = zeros in
  let pos : mutable usize = 0 in
  let ok : mutable bool = true in
  for q in 0 .. n
    invariant pos <= 65536
  do
    let p = ps.[q] in
    let c : usize = p & 4294967295 in
    if ok && c < len m.keys.slot && Pia.Mem.HashMap.seek m c = c then
      (let after = put_entry o pos m.keys.slot.[c] (p / 4294967296) in
       if after <= 65536 then pos <- after else ok <- false)
    else ok <- false
  done;
  ok && flush o pos

(* Sorts the map's entries, most frequent first, into a lease from a
   fresh heap, prints them and gives everything back. *)
let report (r : region) (sp : borrowed inout mutable Pia.Sys.Pages.space r) (m : borrowed counts r) : bool
  requires Pia.Mem.HashMap.valid m
= match Pia.Mem.Heap.make sp 4096 1024 256 16 with
  | Err _ -> false
  | Ok h ->
    let a : mutable Pia.Mem.Heap.typed u64 r = Pia.Mem.Heap.of_heap<u64> h in
    match Pia.Mem.Heap.take a (Pia.Mem.HashMap.size m) with
    | Err _ -> (Pia.Mem.Heap.close a; false)
    | Ok l ->
      let lv : mutable = l in
      let n = gather m lv.slot in
      Pia.Core.Algo.Heap.sort lv.slot.[0 .. n] later;
      let ok = print m lv.slot n in
      Pia.Mem.Heap.give a lv;
      Pia.Mem.Heap.close a;
      ok
```


## main

`cw_main` makes the map, counts the input, prints the report, and frees the
map and its strings on every path:

```pia
(* count-words: 0 when every word was counted and printed, else 1. *)
let cw_main (u : i32) : i32
= let sp : mutable Pia.Sys.Pages.space = { maps = 0 } in
  match made sp with
  | Err _ -> 1
  | Ok fresh ->
    let m : mutable = fresh in
    let ok = count_input m && report sp m in
    Pia.Mem.HashMap.free m;
    if ok then 0 else 1
```


## Words over a rope

[ADR 0133](adr/0133-ropes-of-page-sized-leaves.md) gives text that arrives in
pieces a home: `Pia.Text.Rope`, a spine of same-size leaves, where a word
inside a leaf is lent from it and only a word that straddles two leaves is
copied. The `words` loop in
[tests/std/text_rope.pia](https://github.com/pia-language/pia-lang/blob/main/tests/std/text_rope.pia)
walks a rope that way: `edge` gives the end of the leaf a byte is in,
`piece` lends that leaf's bytes, and `copy` takes the one word in about 500
that runs past it into a scratch buffer.

Count-words could read its whole input into a rope and walk its words so.
It streams 64 KiB chunks instead, as the C, C++ and Rust programs do: holding
the 43 MB input would take about four times their memory, for the same work.

## Proving the page

The whole page proves, every function and every instance of the library's
generic code it uses:

```console
$ piac --verify --iface-path=. countwords.pia.md
...
{{[0-9]+}} proved, 0 failed, 0 skipped
```
