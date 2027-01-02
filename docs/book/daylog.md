# Project: a day in the log

Time to build something whole. Every few minutes the tank's controller writes the level to a file, one reading to a line. At the end of the day someone wants to know how high the water got. Our program reads the file and tells them.

The file isn't perfect. Sometimes the sensor was off and the line is empty, and sometimes it says `ERR`:

```text
870
912

ERR
1204
898
905
```

We want this:

```text
Highest reading: 912 litres
Good lines: 4
Bad lines: 2
```

1204 isn't a reading, because the tank holds 1000. Nothing in this chapter is new to you except the library calls that open and read a file. What's new is deciding where things go.

## Two halves

The file arrives in pieces of a few thousand bytes, and a piece can end anywhere, also in the middle of a number. That is the one tricky thing about this program, so we keep it apart from everything else.

One module, `Daylog.Scan`, takes bytes and keeps count. It knows nothing of files. The other, `Daylog.Main`, opens the file, hands the pieces over and prints the answer. All that can go wrong with the outside world goes wrong there.

Start with `coal new daylog`.

## What do we remember between two bytes?

Think about what the program has to know after it has read `9` and before it reads `12`. It needs the highest reading so far and the two counts. It also needs to know how things stand with the current line, and there are three ways they can: nothing on it yet, a number so far, or something that isn't a reading. That's a variant:

<!-- example: scan.pia -->
```ocaml
module Daylog.Scan : Scan

interface Scan = sig
  let litres = int{0..1000}

  (** What was on the line so far. *)
  let line = type | Empty | Number of litres | Bad

  (** What was in the log so far. *)
  let scan = type { line : line; highest : litres; good : u32; bad : u32 }

  let start : () -> scan

  (** Ends a line, and counts what was on it. *)
  let end_line : (s : scan) -> scan
    ensures result.highest >= s.highest
    ensures (match s.line with
             | Number n -> n <= result.highest
             | Empty -> result = s
             | Bad -> result.highest = s.highest)

  (** Scans the next piece of the log. *)
  let scan_piece : (s : scan) -> (piece : [u8]) -> scan
    ensures result.highest >= s.highest
end

let start () : scan = { line = Empty; highest = 0; good = 0; bad = 0 }

let end_line (s : scan) : scan
= match s.line with
  | Empty -> s
  | Number n ->
    { line = Empty; highest = if n > s.highest then n else s.highest;
      good = s.good +| 1; bad = s.bad }
  | Bad ->
    { line = Empty; highest = s.highest; good = s.good; bad = s.bad +| 1 }

let add_digit (l : line) (digit : int{0..9}) : line =
  match l with
  | Empty -> Number digit
  | Number n -> if n * 10 + digit <= 1000 then Number (n * 10 + digit) else Bad
  | Bad -> Bad

let step (s : scan) (byte : u8) : scan
  ensures result.highest >= s.highest
= let longer : line =
    if byte >= 48 && byte <= 57 then add_digit s.line (byte - 48) else Bad in
  if byte = 10 then end_line s
  else { line = longer; highest = s.highest; good = s.good; bad = s.bad }

let scan_piece (s : scan) (piece : [u8]) : scan
= let now : mutable scan = s in
  for i in 0 .. len piece
    invariant now.highest >= s.highest
  do now <- step now piece.[i] done;
  now
```

This is `src/Daylog/Scan.pia`. Go through it from the top:

- **The state.** `line` can't hold a number and be bad at the same time. `Number` holds a `litres`, so a line with 1204 on it can't be a `Number` at all, and `add_digit` has to say what becomes of it. Leave its `if` out, and the proof fails, with a counterexample such as a line at 896 and the digit 8 coming next.
- **The counts.** They use `+|`, which stops at the largest `u32`. A log with four billion lines would be a strange day, and a count that stays put there does no harm.
- **The loop.** `scan_piece` is the loop from the chapter on readings, with one invariant. It starts from the state it is given, so a number that was cut in two goes on where it stopped. There is no special case for it.

```console
$ piac --verify scan.pia
...
14 proved, 0 failed, 0 skipped
```

## Reading the file

Here is the first part of `src/Daylog/Main.pia`:

<!-- untested: needs the library's interfaces; built, run and tested as a coal package when it was written -->
```ocaml
module Daylog.Main

import Daylog.Scan.Scan { scan, start, end_line, scan_piece }
import Pia.Io.Console.Console { print }
import Pia.Sys.Fs.Fs { file, errno, open_read, read_some, close }

let log_error = type | TooLong

(** Scans what is left of the log, in at most `pieces` pieces. *)
let rec scan_rest (log : file) (s : scan) (pieces : u16)
  : result scan (errno | log_error)
  decreases pieces
= let room : mutable [u8; 4096] = zeros in
  let n = read_some log room? in
  if n = 0 then Ok (end_line s)
  else if pieces = 0 then Err TooLong
  else scan_rest log (scan_piece s room.[0 .. n]) (pieces - 1)

let scan_log () : result scan (errno | log_error) =
  let log = open_read "day.log\0"? in
  let found = scan_rest log (start ()) 250 in
  close log?;
  found
```

`open_read` gives back a `file`, which is `@linear` like the supply valve, so the compiler won't let us forget `close`. It wants a path that ends with a zero byte, as the operating system does, and `\0` in the text is that byte. `read_some` fills as much of `room` as it can, says how much that was, and says 0 at the end of the file. Its contract promises that the number is at most the length of `room`, and that promise is what proves `room.[0 .. n]`.

Look at `pieces`. `scan_rest` calls itself until the file ends, and a function that calls itself has to show that it stops. Does a file always end? Not on every system, and not if something is writing to it faster than we read. So we have to choose how much log we are willing to read. 250 pieces of 4096 bytes come to about a million bytes, which is plenty for a day, and a log that is longer gets an error that says so. We were made to think about that by a `decreases`. Most programs that read files have never been asked.

In `scan_log`, `found` is still a `result`, with no `?` after it. If reading failed, we close the file first and then return what `found` says. A `?` there would leave with the file open, and you know what the compiler says to that.

## Printing the answer

The rest of the file prints:

<!-- untested: needs the library's interfaces; built, run and tested as a coal package when it was written -->
```ocaml
let rec print_number (n : u32) : result unit errno
  decreases n
= (if n >= 10 then print_number (n / 10) else Ok ())?;
  let digit = n % 10 in
  print "0123456789".[digit .. digit + 1]

let report (s : scan) : result unit errno =
  print "Highest reading: "?; print_number s.highest?; print " litres\n"?;
  print "Good lines: "?; print_number s.good?; print "\n"?;
  print "Bad lines: "?; print_number s.bad?; print "\n"

let main () =
  let s = scan_log ()? in
  report s?;
  Ok ()
```

`print` takes bytes, so a number has to be turned into digits. `print_number` prints everything but the last digit by calling itself, and then the last digit, which it finds by taking a slice one byte long out of `"0123456789"`. That slice is in bounds because `n % 10` is less than 10, and Pia works that out from the `%`.

Put the log from the top of this page in `day.log`, next to `coal.toml`, and run it:

```text
$ coal run
coal: built 5 modules, 2 compiled; 28 new goals, 28 solved; every goal has a signed proof
Highest reading: 912 litres
Good lines: 4
Bad lines: 2
```

Then take the file away and run it again:

```text
$ coal run
coal: built 5 modules, 0 compiled; 0 new goals, 0 solved; every goal has a signed proof
pia: main failed: NoEntry
```

## What did we prove?

It pays to ask this at the end of every project. Everything was proved, so what exactly do we know?

We know that the program never reads outside a buffer, never overflows a number, closes its file on every path and always ends. We know that the highest reading never goes down, and that when a line ends with a number, the highest is at least that number.

Nothing says that the program reads `912` as nine hundred and twelve. If `add_digit` put the digits together in the wrong order, and stayed in range while doing it, every goal would still prove. To state that, we would have to write down in a contract what a log means, and then prove that the scanner agrees with it. That can be done, and the part of this book about proving more shows how. For a program of this size, a few examples do the job. They go in `tests/Daylog/Tests/Logs.pia`:

<!-- untested: needs the library's interfaces; built, run and tested as a coal package when it was written -->
```ocaml
module Daylog.Tests.Logs

import Daylog.Scan.Scan { start, end_line, scan_piece }
import Pia.Test.Gen.Gen as G

(** The highest reading in a log that arrives in two pieces. *)
let highest (first : [u8]) (second : [u8]) : u32 =
  (end_line (scan_piece (scan_piece (start ()) first) second)).highest

let sample (n : int{0..4}) : u32 =
  if n = 0 then highest "870\n912\n898\n" ""
  else if n = 1 then highest "870\n9" "12"
  else if n = 2 then highest "ERR\n1204\n" "300\n"
  else if n = 3 then highest "" ""
  else highest "0950\n" "\n"

@test G.examples sample [[0; 912]; [1; 912]; [2; 300]; [3; 0]; [4; 950]]
```

Each row has a number for `sample` and the highest reading we expect. The second row is the one to have: a number cut in two between one piece and the next.

```text
$ coal test
...
coal: testing Daylog.Tests.Logs
7 proved, 0 failed, 0 skipped
5 run cases: 5 passed, 0 failed, 0 not decided
coal: tested 1 module, 0 failed
```

The proofs cover every log there could ever be, for what the contracts say. The tests cover five logs, for what we meant. You want both, and you want to know which of the two you are relying on.

## Try it

1. Someone edits the log on Windows, and now every line ends with `\r\n`. What does the program say about it? Add a test, then fix it. Should `\r` be allowed in the middle of a line?
2. Report the lowest reading too. What is it on a day without readings? You have answered this once before.
3. Print the number of the line that had the highest reading. What does `scan` need to remember, and is there anything about it worth a `where`?
4. Make the report go wrong on purpose. Change `n > s.highest` to `n < s.highest` in `end_line`, and see which of the promises catches it. Then find a mistake that no promise catches and a test does.

That is the end of the second part. You can write programs in Pia now, and say what they promise. So far, though, each of them was about one tank, one sensor and one kind of number. The next part is about writing a thing once and using it for many.
