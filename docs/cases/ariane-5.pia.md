# Ariane 5 flight 501

On 4 June 1996, the first Ariane 5 veered off its path and broke up about
40 seconds into its flight. Both of its inertial reference computers had
shut down within a tenth of a second of each other, and for the same
reason. The [inquiry board][report] traced it to one conversion: a 64-bit
floating-point number, too large for the 16-bit signed integer it was
converted to.

This page is a literate Pia file,
[`docs/cases/ariane-5.pia.md`](https://github.com/pia-language/pia-lang/blob/main/docs/cases/ariane-5.pia.md).
The `pia` block is the fixed program, which the test suite proves, and
the other code block is the broken version, checked to fail exactly as
shown.

## The bug

The number was BH, the horizontal bias, which depends on the rocket's
horizontal velocity. The software came from Ariane 4, and Ariane 5 built up
horizontal velocity much faster. The code that computed BH was not even
needed after lift-off.

The conversion was in Ada, which checks it at run time and raises an
exception. Nothing handled the exception, so the computer stopped. The
backup, running the same software, had already stopped.

The missing protection was a decision. The computer's workload was to stay
under 80%, so the engineers looked at the seven variables whose conversion
could fail and protected four. BH was one of the three left alone, because
they reasoned that it was physically limited or had a large margin. The
report says there was no reference to that justification in the source code.

## The same shape in Pia

This is not the flight software; it is the shape of the bug. In Pia,
converting a float to an integer truncates it, and is allowed only where
the result is proved to fit.

<!-- example: bias.pia -->
<!-- expect: fail -->
```ocaml
let bias (bh : f64) : i16
  requires finite bh
= i16 bh
```

`piac` will not compile it:

```console
$ piac --verify bias.pia
bias.pia:3:3: failed: the float is a number that fits in i16 when truncated
  counterexample: bh = -1.9098170196378518e+92
0 proved, 1 failed, 0 skipped
```

The solver picks a number far outside anything a rocket reaches, because
nothing in the program says what a rocket reaches. Nothing in the flight
software's source said so either.

## Two fixes, proved

One fix is to handle every number. This version returns the nearest end of
the range when the value does not fit, and its postcondition says that a
value that does fit is only truncated.

```pia
let bias (bh : f64) : i16
  requires finite bh
  ensures (-32768.0 < bh && bh < 32767.0) ==> result = i16 bh
= if bh >= 32767.0 then 32767
  else if bh <= -32768.0 then -32768
  else i16 bh
```

The other fix keeps the bare conversion, and with it the 80% workload, by
stating the assumption that made it safe:

```pia
let bias_in_range (bh : f64) : i16
  requires -32000.0 < bh && bh < 32000.0
= i16 bh
```

It costs nothing at run time. Every caller now has to prove that its value
is in that range, so moving the code to a faster rocket, whose velocity
is not known to stay within it, stops the build at the call. The number
32000 is made up for this page.

Every goal on this page is proved:

```console
$ piac --verify ariane-5.pia.md
...
ariane-5.pia.md:81:3: proved: the float is a number that fits in i16 when truncated [smt]
3 proved, 0 failed, 0 skipped
```

## What this does not show

The proof is about the number, not the flight. Clamping a value keeps the
computer running, and whether a clamped bias is good enough to steer by is
a question for the people who design the guidance. The report also blames
the choice to shut a computer down on an exception, and the lack of a test
with Ariane 5's trajectory.

## Sources

- The report of the inquiry board chaired by Professor J. L. Lions, Paris,
  19 July 1996, [reprinted by the University of Minnesota][report].

[report]: https://www-users.cse.umn.edu/~arnold/disasters/ariane5rep.html
