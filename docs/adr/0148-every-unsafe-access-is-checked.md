# 148. Every unsafe memory access is checked, and what is not proved is said at the access

Date: 2026-12-30

Status: Accepted (Dean, 2026-12-31). It follows [ADR 0147](0147-an-address-keeps-its-buffer.md) and "A memory kernel for the prover" in the [design doc](https://claude.ai/artifact/PJZ76bXRWUnQ1CUwjzne36) (#1300). It covers the doc's hazards, and not its proposal for `@base`, which stands on its own.

## Context

An `unsafe view` of an address that a function worked out from a buffer is checked: it lies in the buffer, it is aligned, and a write on either side is seen on the other (ADR 0147). An address that came in as a plain number has no buffer. A view of it is a new buffer that the author vouches for, and nothing is asked. `lib/Pia` has 251 `unsafe view` forms, and most are of that kind.

`Pia.Mem` shows the gap at its smallest. `Heap.pia` has five: two are checked, and three are of a number that a caller gave.

```text
let post (q : borrowed [atomic u64]) (at : u64) (me : int{0..1023}) (x : u64) : unit
= let first : mutable [u64] = unsafe view at 1 in   \ is anything there? whose is it?
  first.[0] <- max u64; ...

... post q (unsafe pointer b.slot) from x ...       \ a block given back: it has a word at least
```

`post` takes a number, since what was lent of a block may be shorter than the word that it writes: a box of a `u8` is lent one byte of a block of eight. Only the comment above it says so, and there is no way to say it in a contract. So three things go unasked:

- whether the eight bytes are in an allocation at all;
- whether they are lent to this call, or were given back;
- and, at the caller, that what it knew of `b.slot` is out of date after the call.

## Decision

### 1. A contract says that bytes are lent: `unsafe lent at n`

`unsafe lent at n` is true where the `n` bytes from the address `at` are in one allocation and lent to the function that says it. It is for a function's `requires`, and for `assume`, on its own or as one side of `&&`, in the modules that may write `unsafe`. An interface that lists the function has to say it too. The count is said with the parameters, numbers and `size_of t`.

```text
let post (q : borrowed [atomic u64]) (at : u64) ... : unit
  requires unsafe lent at 8 && at % 8 = 0
```

- **In the body**, a view of `at` is checked as ADR 0147 checks one of a buffer of `n` bytes: its ends and its alignment are goals. Two views of it see each other's writes, and none may outlive the call.
- **At a call**, it is a goal. It holds where `at` is in a buffer that the caller may write and that has `n` bytes left from there, or where the caller's own contract lends it those bytes. An address that nothing says this of is an error. So is one in a buffer whose elements do not take every value, such as `bool`, since the function may leave any bytes there.
- **After the call**, the caller has the bytes back, and what it knew of them is forgotten. That closes the case that ADR 0147 leaves open: an address handed on without its buffer.
- **Two parameters** that are both lent are apart, as two buffers that may be written are. That is a goal at the call too.

- **Bytes that stay away.** A function that keeps the bytes says so, `ensures unsafe lent at 8 = false`, with the count that its `requires` lent. It has nothing to prove, since the clause only takes from its caller. There, a view of the bytes after the call, another call that is lent them, and another `assume` of them are errors, and so is a view from before the call that is used after it. The caller can give up only what it may: what its own contract lent, where that says the same, or what an `assume` vouched for. Where the program knew the bytes to be part of a buffer, that buffer has to be moved away first, so that nothing else reaches them.

### 2. Four questions at each unsafe access

| Question | It holds where |
| --- | --- |
| in range | the access is within the bytes of its allocation |
| aligned | the address is a multiple of what the type needs |
| lent | the range is lent to this function there, and not given back or on a list |
| whole | a pointer that is read was written as one, and not in parts |

The first two are goals today, for an address with a buffer. A view that section 1 covers gets them too. The last two are what the kernel for ranges of bytes ([Bytes.pia](../../tools/pia-check/Bytes.pia)) answers: the state of a range is a store of its own, and a read of it walks back past the writes to other ranges.

### 3. What is not proved is a warning at the access

Where a question has no answer, because the address was read from memory or came from C, the access has the warning `unsafe_hazard`, which names the question. Two marks quiet it, both on the line, and the trust report lists both:

- `assume unsafe lent at 8`: what the access needs, stated. This is the one to prefer, since what follows is then checked against it.
- `@allow(unsafe_hazard)`, in front of the view: the author accepts that it is not known. After a function's return type, it stands for all of its views.

A question whose answer is *no* is an error, and neither mark quiets it. An access to a range that is known to have been given back is one.

### 4. A listed block is written only by its list

A write to a block that its heap has on a list is an error everywhere but in the functions that push to the list and pop from it, whose contracts say so. The two that push, `post` and `keep_one`, are lent the block's first word and say `ensures unsafe lent at 8 = false`: whoever gave the block back cannot reach it any more.

## Worked example: a heap's give

```text
give h b          b.slot, one byte or more of a block, is lent to the caller, who moves it in
  assume unsafe lent p 8 && p % 8 = 0      p = unsafe pointer b.slot: the whole block comes back
  b ends               b.slot is lent to nobody, so only p reaches the block
  post q p from x      goal: lent p 8, from what was just said
    first.[0] <- ...   goal: in range of the 8 bytes lent; aligned, from the contract
                       post keeps them: a view of p from here on is an error
```

The three views of `Heap.pia` that are trusted today are then checked. One statement takes their place, where the block comes back: that it starts on a word and has eight bytes at least, all of them free to use again. `Pia.Mem.Tiers.offset` proves that of every block that it cuts. What is left to trust is that this block is one of those, which `hand_back` assumes today without saying what it means for the bytes.

## What this leaves

- **Addresses in memory.** A task's handle, a queue's node and a coroutine's frame keep an address and read it back. Until a record's invariant can lend what it points to, each such access states its `assume`. That is no weaker than today, where it states nothing, and the trust report then counts them.
- **Other threads.** What they may do stays with the theorems in `tests/lean/Threads.lean`.
- **Memory of C and of devices.** An extern's contract may say `ensures unsafe lent result n`, which is trusted, as the rest of it is.

- **Bytes given back in another function.** The error follows a call's contract, so it covers the function that made the call and, through its own contract, those that lent it the bytes. An address that was stored before and is read back later is one that nothing vouches for, with its warning. An `assume` inside a loop speaks for each turn of it.

## Checklist

- **Strongest guarantee by default.** The questions are asked with nothing to opt into. An answer of *no* cannot be waved through, and what is not known has a mark on its line.
- **No version numbers in plans.** This belongs to the "memory and containers" theme.
- **Deferred steps.** Only the lending of what a record points to, listed above. No name promises more than it does without it.
- **No workarounds in public APIs.** The form is for modules that write `unsafe`. No signature of `lib/Pia` changes for its users.
- **Benchmarks do like-for-like work.** None is promised. The proof cost of `Pia.Mem` is measured before and after, and nothing is added to compiled code.

## Consequences

- A trusted module outside the library gets new warnings, and an error for an access that is known to be wrong. The error refuses code that was accepted, so it is a breaking change, and ships with a note in the migration guide.
- The trust report says what each unsafe access rests on, where today it says only that there is one.

## Steps

1. `unsafe lent at n` in contracts, the goals at calls and views, and what a call forgets. `Pia.Mem` first: its three trusted views become goals, over one `assume`. Built.
2. The rows for *lent* and *whole* in the core file, and `pia-check` laying them out for its kernel. Built so far: the checker reads where each buffer and view starts, how long it is and that it is aligned from the code (`tools/pia-check/Starts.pia`), and shows that nothing uses the bytes that a call kept after it (`tools/pia-check/Gone.pia`), that a call lends the bytes that the function asks for (`tools/pia-check/Lends.pia`), and that a view of a buffer as another type stays in it (`tools/pia-check/Within.pia`). The core file marks a view whose bytes a contract or an `assume` says are lent, and one that nothing vouches for. Left: *whole*.
3. The warning, on by default since `Pia.Mem` has none, and the error for an address that can only be wrong (0, misaligned, or past the last one). Built (`tests/lint/unsafe_hazard.pia`, `tests/verify/wrong_views.pia`). The error for bytes that were given back, a listed block's among them, is built too (`tests/irgen/lent_given_errors.pia`). `Pia.Sync`, `Pia.Chan`, `Pia.Task`, `Pia.Io`, `Pia.Sys`, `Pia.Coro` and `Pia.Gpu` say what they are lent, and no module of the library has the warning.

## Alternatives

- **Pass the slice instead of the number.** This should be done wherever it can be. It cannot where the bytes are more than what was lent, as `post`'s are, or where the address goes through a word of memory.
- **A lint alone.** A warning with nothing to prove it away would be marked and forgotten.

## Open questions

- **The word.** `unsafe lent at n` stands beside `unsafe view`, `unsafe pointer` and `unsafe loan`. `loan` makes one and `lent` asks for one, which are close. I recommend `lent` all the same, since the rest of the memory theory uses it.
- **Is a write to a listed block an error or a warning?** An error, as is every access that is known to be wrong (Dean, 2026-12-31).
