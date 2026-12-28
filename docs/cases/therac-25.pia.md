# Therac-25

The Therac-25 was a radiation therapy machine whose safety depended largely
on software, where the Therac-20 before it had independent hardware
circuits. In March and April 1986, two patients at the East Texas Cancer
Center in Tyler were given massive overdoses, and both died of them. In
January 1987 it happened again in Yakima, Washington, through a different
bug, and that patient died in April. Nancy Leveson and Clark Turner's
[investigation][leveson] is the standard account.

Both bugs let the machine fire while the turntable was in the wrong place.
At Tyler, two tasks disagreed about the treatment. At Yakima, a one-byte
counter came round to zero, and zero meant that nothing needed checking.

This page is a literate Pia file,
[`docs/cases/therac-25.pia.md`](https://github.com/pia-language/pia-lang/blob/main/docs/cases/therac-25.pia.md).
The `pia` blocks are the fixed program, which the test suite proves, and
the other code blocks are the broken versions, each checked to fail
exactly as shown.

## Tyler: an edit nobody noticed

The operator typed a mode and an energy. One task read them and set the
bending magnets, which takes about 8 seconds. Another task moved the
turntable to match. If the operator went back and changed the mode within
those 8 seconds, the turntable followed the edit, but the magnet task had
stopped looking for edits after its first short wait. It went on with the
old settings, and the software had no check that the two agreed.

### The same shape in Pia

This is not the machine's code; it is the shape of the bug. The record
holds what the operator asked for, whether the X-ray target is in the
beam's path, whether the magnets are set for the high X-ray energy, and
whether the beam may be turned on. `safe` is the rule that matters: a beam
that is ready at high energy has the target in its path.

<!-- example: setup.pia -->
<!-- expect: fail -->
```ocaml
let machine = type { xray_asked : bool; target_in : bool; high_energy : bool; ready : bool }
let safe (m : machine) : bool = if m.ready && m.high_energy then m.target_in else true

(* The magnets start to move. They take about 8 seconds. *)
let start (m : machine) : machine
  ensures safe result
= { xray_asked = m.xray_asked; target_in = m.target_in; high_energy = m.xray_asked; ready = false }

(* The operator edits the mode, and the turntable follows. *)
let edit (m : machine) (xray : bool) : machine
  ensures safe result
= { xray_asked = xray; target_in = xray; high_energy = m.high_energy; ready = false }

(* The 8 seconds are over. *)
let finish (m : machine) : machine
  requires safe m
  ensures safe result
= { xray_asked = m.xray_asked; target_in = m.target_in; high_energy = m.high_energy; ready = true }
```

`piac` will not compile it:

```console
$ piac --verify setup.pia
setup.pia:6:3: proved: the postcondition holds [presburger]
setup.pia:11:3: proved: the postcondition holds [presburger]
setup.pia:17:3: failed: the postcondition holds
  counterexample: m.xray_asked = false, m.target_in = false, m.high_energy = true, m.ready = false
2 proved, 1 failed, 0 skipped
```

The counterexample is the Tyler accident. The operator now asks for
electrons, the target has moved out of the way, and the magnets are still
set for X-rays. Nobody had to think of typing quickly. `finish` may start
from any state that `safe` allows, and an edit during those 8 seconds
leaves the machine in this one.

### The fix, proved

The fixed `finish` compares the magnets and the target with what the
operator asks for now. If an edit came in between, the beam is not ready,
and set-up has to start again.

```pia
let machine = type { xray_asked : bool; target_in : bool; high_energy : bool; ready : bool }
let safe (m : machine) : bool = if m.ready && m.high_energy then m.target_in else true

(* The magnets start to move. They take about 8 seconds. *)
let start (m : machine) : machine
  ensures safe result
= { xray_asked = m.xray_asked; target_in = m.target_in; high_energy = m.xray_asked; ready = false }

(* The operator edits the mode, and the turntable follows. *)
let edit (m : machine) (xray : bool) : machine
  ensures safe result
= { xray_asked = xray; target_in = xray; high_energy = m.high_energy; ready = false }

(* The 8 seconds are over. The beam is ready only if no edit came in between. *)
let finish (m : machine) : machine
  ensures safe result
= let same = m.high_energy = m.xray_asked && m.target_in = m.xray_asked in
  { xray_asked = m.xray_asked; target_in = m.target_in; high_energy = m.high_energy; ready = same }
```

### Two tasks, one machine

The operator and the magnets run at the same time, so the program also has
to say how they share the record. A function marked `@threadsafe` may run
on several threads at once, and `piac` refuses one that uses ordinary
module state:

<!-- example: shared.pia -->
<!-- expect: fail -->
```ocaml
let ready : mutable bool = false

let set_ready () : unit @threadsafe = ready <- true
```

```console
$ piac --verify shared.pia
shared.pia:3:1: error: 'set_ready' is @threadsafe, so it may run on several threads at once, but it uses the module state 'ready'
  let set_ready () : unit @threadsafe = ready <- true
  ^
```

Marking the state `@locked` gives it a lock, which each function that
names it holds while it runs. The invariant has to be true whenever the
lock is free, so it holds in whatever order the two tasks take their turns.

```pia
let shared : mutable machine @locked invariant safe shared
= { xray_asked = false; target_in = false; high_energy = false; ready = false }

let start_task () : unit @threadsafe = shared <- start shared
let edit_task (xray : bool) : unit @threadsafe = shared <- edit shared xray
let finish_task () : unit @threadsafe = shared <- finish shared
```

A lock alone would not have saved anyone. The broken `finish` behind the
same lock is still refused, because the edit comes between two locked
steps and not inside one.

## Yakima: a flag that counted

Before treatment, a set-up test ran several hundred times while it waited
for the rest of the machine. Each pass added one to a shared variable,
`Class3`, to say that the collimator's position still had to be checked.
Another task made the check only if `Class3` was not zero. The variable
was one byte long, so on every 256th pass it was zero and the check was
skipped. The operator pressed the set button at that moment.

The machine's addition wrapped around, so this version asks for that:

<!-- example: class3.pia -->
<!-- expect: fail -->
```ocaml
(* 0 means that nothing needs checking. *)
let mark_due (class3 : u8) : u8 @overflow(wrap)
  ensures result <> 0
= class3 + 1
```

```console
$ piac --verify class3.pia
class3.pia:3:3: failed: the postcondition holds
  counterexample: class3 = 255
0 proved, 1 failed, 0 skipped
```

255 is the one value that goes wrong, and testing has to meet it to find
it. Without `@overflow(wrap)`, which is Pia's default, the addition itself
is refused with the same value.

The flag only ever needed to be set. This version proves for every input:

```pia
(* 0 means that nothing needs checking. *)
let mark_due (class3 : u8) : u8
  ensures result <> 0
= 1
```

Every goal on this page is proved:

```console
$ piac --verify therac-25.pia.md
...
therac-25.pia.md:137:41: proved: the precondition of 'finish_task' holds [presburger]
17 proved, 0 failed, 0 skipped
```

## What this does not show

The proof covers the rule that was written down, so somebody still has to
write `safe`. Leveson and Turner warn against treating the accidents as two
bugs to be fixed: the machine relied on software where hardware used to
stand guard, and the manufacturer at first said the overdoses were impossible. A proof of this program would have
stopped these two mistakes. It says nothing about sensors that misread,
or about a rule nobody thought to state.

## Sources

- Nancy Leveson and Clark S. Turner, "An Investigation of the Therac-25
  Accidents", IEEE Computer 26(7), July 1993, pages 18 to 41, reprinted by
  MIT: [part II][part2] on Tyler and the data-entry task, and
  [part III][leveson] on the missed edit, Yakima and `Class3`.

[part2]: https://web.mit.edu/6.033/2004/wwwdocs/papers/Therac_2.html
[leveson]: https://web.mit.edu/6.033/2004/wwwdocs/papers/Therac_3.html
