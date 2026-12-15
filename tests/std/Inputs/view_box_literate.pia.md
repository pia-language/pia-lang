# A view boxed in a literate file

A literate page that boxes a view (#1464): the box's expansion reads the
program's code again, which must be the page's `pia` blocks, not its prose.
`view_box_literate.pia` proves this page.

```pia
import Pia.Range.Laws

let bag = type { xs : [u8] }
let spec ok (b : bag) : bool = true
let spec span (b : bag) (lo : usize) (hi : usize) : usize = if lo <= hi && hi <= len b.xs then hi - lo else 0
let spec entry (b : bag) (lo : usize) (hi : usize) (i : usize) : u8 = if i < span b lo hi then b.xs.[lo + i] else 0
let spec cursor (b : bag) (lo : usize) (hi : usize) (c : usize) : bool = c = lo
let begin (b : bag) (lo : usize) (hi : usize) : usize ensures cursor b lo hi result = lo
let more (b : bag) (lo : usize) (hi : usize) (c : usize) : bool
  ensures cursor b lo hi c ==> result = (span b lo hi > 0)
= c < hi && hi <= len b.xs && lo <= c
let item (b : bag) (lo : usize) (hi : usize) (c : usize) : u8
  requires cursor b lo hi c && c < hi && hi <= len b.xs
  ensures result = entry b lo hi 0
= b.xs.[c]
let after (b : bag) (lo : usize) (hi : usize) : usize
  requires span b lo hi > 0
  ensures span b result hi = span b lo hi - 1
  ensures forall (i in 0 .. span b result hi). entry b result hi i = entry b lo hi (i + 1)
= lo + 1

let walked (v : view u8) : unit
  requires ok v
= for x in v do () done
```

`one` walks a window of `bag` through a `view u8` box:

```pia
let one (a : bag) : unit
= let t : Pia.Range.range_view bag usize = { src = a; lo = 0; hi = 4 } in
  walked (widen t)
```
