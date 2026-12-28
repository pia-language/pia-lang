# 142. A profile says what a build has: a target with no operating system starts with nothing plugged in, and a function that reaches a missing part is refused at its line

Date: 2026-12-28

Status: Proposed. Dean asked how Pia's features map to bare metal software, and how they are plugged in or switched off, such as threads in a DSP kernel (2026-12-28). Dean then decided on the [design doc](https://claude.ai/artifact/2whyQzKvcaHQcS4huzdLmC) that a bare target starts empty and lists what it has, that QEMU's arm64 `virt` is the first board, that a profile with interrupt handlers refuses floats unless it asks for them, and that device registers come next ([ADR 0143](0143-device-registers-and-board-maps.md)). The rest of this ADR is for review. Nothing here is built. Builds on [ADR 0049](0049-targets-are-theories.md) (targets are theories), [ADR 0119](0119-coroutines-on-stacks-proved-big-enough.md) (stack bounds) and [ADR 0141](0141-what-may-be-read-and-written.md) (derived marks).

## Context

Most of the library needs no operating system. On main at `fe5767ad`, 134 of the 199 library modules link with no outside symbol beyond `memcpy` and its family, 128-bit division and `abort`. Pages alone bring that to 168. `piac --target=aarch64-unknown-none-elf` emits freestanding objects today, and proved kernels built that way boot in QEMU.

What is missing is a way to say what a build may use. This proves, and compiles for that target without a word:

```ocaml
let gain (xs : inout mutable [i16; 64]) : unit
= spread i in 0 .. 64 do xs.[i] <- xs.[i] / 2 done
```

The object asks for `__pia_spread`, so only a linker refuses it, perhaps one that somebody else runs.

Other languages draw this line in fixed places. Rust has `core`, `alloc` and `std`. Ada's `Profile` pragma names a set of restrictions, such as Ravenscar, and GNAT ships a run-time library to match each family. `piac` already works out what each function reaches, so Pia needs no fixed levels.

## Decision

### 1. The system is reached through seams

A **seam** is a part of the system that library code reaches through one interface. An interface says which seam it is with `@seam(name)`.

| Seam | What supplies it on a hosted target | What reaches it |
| --- | --- | --- |
| `pages` | `Pia.Sys.Pages` | the default heap, and every container on it |
| `stacks` | `Pia.Coro.Memory` | coroutines and green threads |
| `slots` | the slots that `piac` emits for each thread | `@per_thread` states |
| `threads` | `Pia.Sys.Thread`, `Pia.Sys.Bell`, `Pia.Sys.Helper` | `spread`, `Pia.Task.Crew` |
| `clock` | `Pia.Sys.Poll` | sleeping and time limits |
| `files`, `net`, `process` | `Pia.Sys` | `Pia.Io` and the modules above it |
| `gpu`, `repl` | `Pia.Gpu`, `Pia.Repl` | `@place(gpu)`, embedded sessions |

`Pia.Mem.Spans`, `Pia.Mem.Heap` and `Pia.Sync.Handover` call `madvise`, `munmap` or `sched_yield` themselves. Those calls move behind the interfaces, or a kernel could not supply its own pages.

### 2. What a function reaches is a derived mark: `@uses`

`piac` works out the seams that each function reaches and writes `@uses(threads)` after its type in the interface. It joins `@spreads`, `@changes` and `@stores` as a derived mark of ADR 0141: worked out from the body, with a hash of its own, and a promise only where the author writes it by hand.

- A call adds what the callee uses, a `spread` adds `threads`, and a `@per_thread` state adds `slots`.
- Making a function into a value counts as using what it uses, and so does boxing one or an object with `widen`. A call through a reference or a box therefore needs no mark of its own.
- A generic function's mark is worked out for each instance.
- An `extern` has no body to follow, so it states its own. One that says nothing is refused in a build with a profile, since nobody knows what it reaches.

### 3. A profile is a Pia value that the build names

```ocaml
let meta audio_core : profile =
  { target = Board.audio;
    plugs  = [];                 \ no pages, no threads, no clock
    limits = [stack 512; bounded_loops] }

let meta small_os : profile =
  { target = Board.arm64_virt;
    plugs  = [pages Kernel.Frames; slots Kernel.Cores; clock Kernel.Timer; handlers];
    limits = [stack 16384; trusted [Kernel.Boot; Board.Devices]] }
```

A build names it with `piac --profile=Kernel.Profiles.small_os`, a `profile` attribute in Bazel, or a line in `coal.toml`. No keyword is added.

- **Plugs** name the module behind each seam. It has to meet the seam's interface, contracts included, so nothing above the seam is proved again.
- **A seam with no plug is off.** Nobody keeps a list of forbidden features.
- **A target with no operating system has the empty profile** until the build names another. This is the strongest guarantee by default ([ADR 0004](0004-strongest-guarantee-by-default.md)).
- **A hosted target has every plug**, as today, until the build names a profile. A DSP kernel can so be built and tested on Linux under the profile it ships with.

### 4. Limits cover what is not a seam

| Limit | Meaning | Checked |
| --- | --- | --- |
| `stack n` | every entry point's stack bound is at most n bytes | against the object's frames, as ADR 0119 does |
| `bounded_loops` | every entry point states `costs iterations` | when the module is proved |
| `trusted [...]` | the only modules that may be `@trusted` | when each module is proved, and at link |

Floats are a plug and not a limit, because of handlers. An interrupt has to save every register that the code it interrupts may be using. So a profile that lists `handlers` has no floats and no vectors unless it lists `floats` too, and one without handlers has them.

Without floats, `piac` refuses `f32`, `f64` and `simd` in code, and tells LLVM to leave the float and vector registers alone. LLVM otherwise uses them for plain integer copies. The object is then checked for them. Contracts may still use reals.

### 5. Three checks

1. **When a module is proved.** The error is at the line that asks, and names the calls that lead to the seam:

    ```text
    rogue.pia:6:3: error: 'gain' starts a spread, which uses 'threads', and the profile
    'audio_core' has no plug for it
      fix: write 'for', or plug 'threads' in the profile
    ```

2. **When its object is made.** Frames fit the stack limit, and no register is used that the profile refuses.
3. **When the image is linked.** Each module's certificate lists what its functions use. `pia-cert check` compares that with the profile, for the functions that the image keeps, and refuses any undefined symbol. A library built elsewhere is covered here.

### 6. Targets with no operating system

- **`aarch64-unknown-none-elf` and `x86_64-unknown-none-elf` get models of `Pia.Target`.** A module that names `Target` is refused for them today. Both processors meet the present axioms, so the theory does not change yet.
- **No red zone on x86_64.** A leaf function may keep data below the stack pointer there, and an interrupt on the same stack overwrites it. `piac` does so today. It is turned off for every target with no operating system, whatever the profile.
- **What the compiler itself calls**, `memcpy` and its family and 128-bit division, comes from a Pia module that is linked into the image.
- **`abort` needs a plug, `stop`.** It is the only one that every image must have, since a board decides what stopping means.

## Steps

| Step | What | Size |
| --- | --- | --- |
| 1 | The two target models, no red zone, and the compiler's own calls supplied in Pia | S |
| 2 | `@seam` and the derived mark `@uses`, in interfaces and certificates | M |
| 3 | Profiles: the value, the flag, the Bazel attribute, and the check at the line | M |
| 4 | Limits, no-float code, and the checks of the object and the image | M |
| 5 | The pages seam closed, and a QEMU kernel that keeps a hash map on the default heap | M |

Sizes compare the steps with each other; they are not durations. CI boots each step's kernels in QEMU.

## Before you propose an ADR

- **Strongest guarantee by default.** A target with no operating system has nothing until the build lists it. Each relaxation is a line in the profile.
- **No version numbers.** Every step adds a feature, so each goes to a minor release.
- **Deferred steps.** Until step 2, `spread` for a bare target is still refused only by the linker. Until step 5, a profile cannot plug `pages`, so a bare target has pools and slabs over its own memory but no default heap. Cores with no pages, cache or vectors need `Pia.Target` split into what every core has and what some have. That waits for 32-bit `usize` (#792, #793, #794), and those targets are refused until then. None is weaker than its name.
- **No workarounds in public APIs.** No function gains a parameter. Seams are the interfaces that exist, and three modules stop going around them.
- **Benchmarks.** None promised.

## Consequences

- "No threads in this kernel" is a checked fact about an image, and its certificate says so.
- An interface shows what each function reaches. Starting to use a seam breaks only the builds that do not have it.
- The library is compiled for each bare target, as prebuilt modules are for one target only.
- A foreign function needs one more fact, but only in builds with a profile.
- The rules for interrupt handlers, which get an ADR after 0143, can reuse `@uses`: a handler may not reach `pages`, `threads` or `clock`.

## Alternatives

- **List what is refused**, as Ada's restrictions do. It misses whatever nobody listed. Dean chose the other way.
- **Fixed levels**, as `core`, `alloc` and `std`. A kernel with pages and no threads, or a clock and no heap, fits none.
- **Leave it to the linker.** The error then names a symbol and no line, and comes after the object has shipped.
