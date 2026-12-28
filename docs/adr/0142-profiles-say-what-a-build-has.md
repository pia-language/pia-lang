# 142. Operations are checked against a model of the machine, and a profile says what a build has: a target with no operating system starts with nothing plugged in, and a function that reaches a missing part is refused at its line

Date: 2026-12-28

Status: Accepted (Dean, 2026-12-28). Dean asked how Pia's features map to bare metal software, and how they are plugged in or switched off, such as threads in a DSP kernel (2026-12-28). Dean then decided on the [design doc](https://claude.ai/artifact/2whyQzKvcaHQcS4huzdLmC) that a bare target starts empty and lists what it has, that QEMU's arm64 `virt` is the first board, that a profile with interrupt handlers refuses floats unless it asks for them, and that device registers come next ([ADR 0143](0143-device-registers-and-board-maps.md)). Dean then asked for the checks to run against a model of the device or target instead of being built into the compiler (2026-12-28), which is section 2. Nothing here is built. Builds on [ADR 0049](0049-targets-are-theories.md) (targets are theories), [ADR 0119](0119-coroutines-on-stacks-proved-big-enough.md) (stack bounds) and [ADR 0141](0141-what-may-be-read-and-written.md) (derived marks).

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

### 2. Operations are checked against a model of the machine

The compiler has one check, and no list of what a device can do. An operation says what it **needs**, a machine's model says what it **offers**, and the check compares the two.

`Pia.Simd` works this way today: a vector wider than the machine's registers is a type error, by a rule in Pia, `let meta fits (t : type) (k : usize) : bool = k > 0 && k * bits t <= target_value "vector_bits"`. The GPU does not. Its rules are C++ in `src/gpu/Place.cpp`: which core operations may run, `f32` as the only float, no division, one-dimensional buffers, no call stack.

- **A need is a type-level predicate over `Pia.Target`**, written with `target_value` as `fits` is. Each core operation has one, in a Pia file built into `piac` beside `Target.pia`. A library function states its own with `@needs(p)`, such as `@needs(offers_seam "clock")`. A user's module may add a need, with the model value that it reads.
- **A machine is a model of `Pia.Target`**: a processor and its board, a GPU, or an interrupt level, which is the processor's model with waits taken out, and floats too unless the profile has them.
- **The model in force depends on where code runs.** The build picks the processor's, `@place` a device's, and a handler's mark its interrupt level's.
- **An offer names its theory.** The Apple GPU offers `f32` addition under the float model that flushes subnormals, so proofs of code placed there use that model. A model that offers an operation and names no theory for it is refused.
- **A model offers no more than its code generator can produce.** `piac` checks this when it reads the model, since a model says that an operation is allowed and not how it is done.

Needs are constants once the model is known, so the check is folding and never a solver query.

`Pia.Target` has axioms that a GPU or a small core does not meet, such as a page size and 128-bit vectors. They move behind the offer they belong to, and hold only where the model makes that offer.

**The width of `usize` is one of these facts**, with no floor that every program shares (Dean, 2026-12-28; this replaces the 32-bit floor of the `usize` audit, and amends the `ptr_bits >= 32` axiom of [ADR 0049](0049-targets-are-theories.md)).

- A new value, `size_bits`, is 64 on today's targets, 32 on a Cortex-M and 16 on the smallest chips. It is separate from `ptr_bits`, since an address can be wider than a size. The theory says only that it is at least 16.
- A build for one target uses the exact width, so `max usize` is a constant there.
- A portable module is proved for every width that it accepts: from 16 bits up if it says nothing, or from what its need says, as in `@needs(target_value "size_bits" >= 32)`. A target with narrower sizes refuses the module by that need.
- The library's modules start with the 32-bit need, and each drops it once it proves at 16 bits.

What stays in the compiler is how work is launched. The rule that a host loop may not read a buffer that queued GPU work writes comes from ADR 0068's command buffers, not from the device.

### 3. What a function needs is a derived mark: `@uses`

`piac` works out the needs of each function and writes those that not every model meets after its type in the interface, as `@uses(threads)`. Seams are the ones that reach furthest. It joins `@spreads`, `@changes` and `@stores` as a derived mark of ADR 0141: worked out from the body, with a hash of its own, and a promise only where the author writes it by hand.

- A call adds what the callee uses, a `spread` adds `threads`, and a `@per_thread` state adds `slots`.
- Making a function into a value counts as using what it uses, and so does boxing one or an object with `widen`. A call through a reference or a box therefore needs no mark of its own.
- A generic function's mark is worked out for each instance.
- An `extern` has no body to follow, so it states its own. One that says nothing is refused in a build with a profile, since nobody knows what it reaches.

### 4. A profile is a Pia value that the build names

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

The target is a model of section 2. A seam is offered exactly when it has a plug, so the check of a profile is the check of section 2.

A build names it with `piac --profile=Kernel.Profiles.small_os`, a `profile` attribute in Bazel, or a line in `coal.toml`. No keyword is added.

- **Plugs** name the module behind each seam. It has to meet the seam's interface, contracts included, so nothing above the seam is proved again.
- **A seam with no plug is off.** Nobody keeps a list of forbidden features.
- **A target with no operating system has the empty profile** until the build names another. This is the strongest guarantee by default ([ADR 0004](0004-strongest-guarantee-by-default.md)).
- **A hosted target has every plug**, as today, until the build names a profile. A DSP kernel can so be built and tested on Linux under the profile it ships with.

### 5. Limits cover what is not a seam

| Limit | Meaning | Checked |
| --- | --- | --- |
| `stack n` | every entry point's stack bound is at most n bytes | against the object's frames, as ADR 0119 does |
| `bounded_loops` | every entry point states `costs iterations` | when the module is proved |
| `trusted [...]` | the only modules that may be `@trusted` | when each module is proved, and at link |

Floats are a plug and not a limit, because of handlers. An interrupt has to save every register that the code it interrupts may be using. So a profile that lists `handlers` has no floats and no vectors unless it lists `floats` too, and one without handlers has them.

Without floats, `piac` refuses `f32`, `f64` and `simd` in code, and tells LLVM to leave the float and vector registers alone. LLVM otherwise uses them for plain integer copies. The object is then checked for them. Contracts may still use reals.

### 6. Three checks

1. **When a module is proved.** The error is at the line that asks, and names the calls that lead to the seam:

    ```text
    rogue.pia:6:3: error: 'gain' starts a spread, which uses 'threads', and the profile
    'audio_core' has no plug for it
      fix: write 'for', or plug 'threads' in the profile
    ```

2. **When its object is made.** Frames fit the stack limit, and no register is used that the profile refuses.
3. **When the image is linked.** Each module's certificate lists what its functions use. `pia-cert check` compares that with the profile, for the functions that the image keeps, and refuses any undefined symbol. A library built elsewhere is covered here.

### 7. Targets with no operating system

- **`aarch64-unknown-none-elf` and `x86_64-unknown-none-elf` get models of `Pia.Target`.** A module that names `Target` is refused for them today. Both processors meet the present axioms, so they need no offers taken away.
- **No red zone on x86_64.** A leaf function may keep data below the stack pointer there, and an interrupt on the same stack overwrites it. `piac` does so today. It is turned off for every target with no operating system, whatever the profile.
- **What the compiler itself calls**, `memcpy` and its family and 128-bit division, comes from a Pia module that is linked into the image.
- **`abort` needs a plug, `stop`.** It is the only one that every image must have, since a board decides what stopping means.

## Steps

| Step | What | Size | Issue |
| --- | --- | --- | --- |
| 1 | The two target models, no red zone, and the compiler's own calls supplied in Pia | S | [#2245](https://github.com/pia-language/pia-lang/issues/2245) |
| 2 | Needs and offers: the check, the rules of the core operations, and `Pia.Target`'s axioms behind their offers | L | [#2246](https://github.com/pia-language/pia-lang/issues/2246) |
| 3 | The Apple GPU as a model, with its rules out of `Place.cpp`; its tests stay as they are | M | [#2247](https://github.com/pia-language/pia-lang/issues/2247) |
| 4 | `@seam` and the derived mark `@uses`, in interfaces and certificates | M | [#2248](https://github.com/pia-language/pia-lang/issues/2248) |
| 5 | Profiles: the value, the flag, the Bazel attribute, and the check at the line | M | [#2249](https://github.com/pia-language/pia-lang/issues/2249) |
| 6 | Limits, no-float code, and the checks of the object and the image | M | [#2250](https://github.com/pia-language/pia-lang/issues/2250) |
| 7 | The pages seam closed, and a QEMU kernel that keeps a hash map on the default heap | M | [#2251](https://github.com/pia-language/pia-lang/issues/2251) |

Sizes compare the steps with each other; they are not durations. CI boots each step's kernels in QEMU.

## Before you propose an ADR

- **Strongest guarantee by default.** A target with no operating system has nothing until the build lists it. Each relaxation is a line in the profile.
- **No version numbers.** Every step adds a feature, so each goes to a minor release.
- **Deferred steps.** Until step 5, `spread` for a bare target is still refused only by the linker. Until step 3, the GPU keeps its own rules, which refuse the same programs. Until step 7, a profile cannot plug `pages`, so a bare target has pools and slabs over its own memory but no default heap. Models of small cores wait for a `usize` that follows the model (#792, #793, #794), and those targets are refused until then. A 16-bit target also needs a code generator, which no step here builds. None is weaker than its name.
- **No workarounds in public APIs.** No function gains a parameter. Seams are the interfaces that exist, and three modules stop going around them.
- **Benchmarks.** None promised.

## Consequences

- "No threads in this kernel" is a checked fact about an image, and its certificate says so.
- An interface shows what each function reaches. Starting to use a seam breaks only the builds that do not have it.
- A new device needs a model, a code generator and a test battery, and no new checks in the compiler.
- A model is a claim about hardware, so it is listed as trusted. The evidence is a battery run on the device, as for the GPU's floats.
- The library is compiled for each bare target, as prebuilt modules are for one target only.
- A foreign function needs one more fact, but only in builds with a profile.
- The rules for interrupt handlers, which get an ADR after 0143, are mostly a model: an interrupt level that offers no `pages`, `threads` or `clock`.

## Alternatives

- **List what is refused**, as Ada's restrictions do. It misses whatever nobody listed. Dean chose the other way.
- **Fixed levels**, as `core`, `alloc` and `std`. A kernel with pages and no threads, or a clock and no heap, fits none.
- **Rules in the compiler for each device**, as the GPU has today. A second device needs a second copy, and a user cannot add one.
- **Leave it to the linker.** The error then names a symbol and no line, and comes after the object has shipped.
