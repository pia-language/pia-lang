# 143. Device registers are library types whose reads and writes all happen, and one map per board holds the trusted addresses

Date: 2026-12-28

Status: Accepted (Dean, 2026-12-28). Dean wants very little unsafe code or undefined behaviour in Pia, with the assumptions moved to targets with theories and models, and chose registers and board maps as the first work after profiles (2026-12-28, on the [design doc](https://claude.ai/artifact/2whyQzKvcaHQcS4huzdLmC)). A prototype of section 1 runs; nothing is in the library. Builds on [ADR 0142](0142-profiles-say-what-a-build-has.md) (profiles), [ADR 0065](0065-lowerings-written-in-pia.md) (`@lower`) and [ADR 0049](0049-targets-are-theories.md) (targets are theories).

## Context

A driver talks to a device by reading and writing fixed addresses. The only way to reach one today is `unsafe view`, which gives ordinary memory, and ordinary memory is wrong here in two ways:

- **Writes disappear.** A proved loop that sent a 29-byte message to a serial port, one byte at a time, printed only its last byte in QEMU. The writes go to one address, so LLVM keeps the last.
- **Reads merge.** Two reads of a status register become one, and the prover agrees, since ordinary memory does not change by itself.

Viewing the address as an atomic cell prints the message. That is a workaround: atomics order threads, and do not promise that each access happens.

LLVM's volatile accesses do. The [language reference](https://llvm.org/docs/LangRef.html#volatile-memory-accesses) forbids changing their number, or their order relative to each other.

## Decision

### 1. `Pia.Device` has three register types, in Pia

| Type | Operations | For |
| --- | --- | --- |
| `register t` | `read r`, `write r v` | control and data |
| `status t` | `read r` | registers that only the device writes |
| `command t` | `write r v` | registers that cannot be read back |

`read` and `write` are Pia functions with a `@lower` to `llvm.load volatile` and `llvm.store volatile`, so nothing is added to the language. `t` is an unsigned integer of 8 to 64 bits, and no wider than the target's pointers, so each access is one instruction.

- **Each `read` is a new value.** Its contract promises nothing about the result, so `read r = read r` does not prove.
- **`write` promises nothing about later reads.** The device decides what those give.

A prototype with these two lowerings proves all of its 9 goals, prints a short message whole in QEMU, and fails to prove `read r = read r`, as it should.

### 2. A device is a record of registers

```ocaml
\ In the board map.
let pl011 = type {
  data : command u32;
  flag : status u32
} @linear

\ In the driver, with no unsafe code.
let put (u : borrowed inout mutable pl011) (b : u8) : result unit timeout
= let tries : mutable u32 = 100'000 in
  while read u.flag & tx_full <> 0 && tries > 0
    decreases tries
  do tries <- tries - 1 done;
  if tries = 0 then Err Timeout else (write u.data b; Ok ())
```

- **The loop has to give up.** Nothing says that the device will ever be ready, so a loop that only waits for it has no measure and does not prove.
- **One holder at a time.** The record is `@linear` and `write` needs it `inout`, so two parts of a program cannot both be in the middle of using the port.

### 3. The board map is a module, and the only trusted part

A board map lists a board's devices, memory and interrupts, in a `@trusted` module that the profile names. It makes each device's record once, and the program's entry point receives them all by move:

```ocaml
let devices = type { uart : pl011; timer : generic_timer } @linear

let start (d : moved Board.devices) : unit = ...
```

Its trust is a short list, and the trust report prints it:

- the device answers at that address, with registers of those widths;
- the address is device memory, so the processor neither caches nor reorders accesses to it;
- an access has no effect on the program's own memory, except through the memory a device is lent (section 5).

What can be checked is checked: each address is a multiple of its register's size, no two registers overlap, and none lies in the RAM that the image uses.

The map can come from a vendor's register description, through a generator like the one that writes `Pia.Sys.Posix`. A generated map is reviewed and committed like any other source.

### 4. Protocols are theories

Some registers may be written only in some states: a clock is enabled before the port, and a baud rate is set while the port is off. The built-in `machine` metaprogram already makes a theory from a table of transitions. A device record carries the state in a `spec` field, and the map's functions state the transitions:

```ocaml
let enable (u : borrowed inout mutable pl011) : unit
  requires Uart.at u.state = Off
  ensures Uart.at u.state = On
```

The table is a claim about the device, so it is listed as trusted with the addresses.

### 5. Order, and what is left out

- **Between accesses to devices**, the compiler keeps the order of the program. On arm64, accesses to one device arrive in that order, and accesses to two may not. `Pia.Device.settle ()` is the barrier between them, with one lowering per target.
- **Between devices and ordinary memory**, neither the compiler nor the processor keeps an order. A driver that fills a buffer and then tells a device to read it needs more than `settle`. That is a loan to the device, with its own state and barriers, and gets its own ADR.

## Steps

| Step | What | Size | Issue |
| --- | --- | --- | --- |
| 1 | `Pia.Device`: the three types, `read`, `write` and `settle`, with tests that count the accesses in the object | S | [#2252](https://github.com/pia-language/pia-lang/issues/2252) |
| 2 | The map of QEMU's arm64 `virt` board and its checks | M | [#2253](https://github.com/pia-language/pia-lang/issues/2253) |
| 3 | A serial driver with no unsafe code, booted in CI | S | [#2254](https://github.com/pia-language/pia-lang/issues/2254) |
| 4 | Protocols: device state from `machine`, on the serial port | S | [#2255](https://github.com/pia-language/pia-lang/issues/2255) |
| 5 | The generator from register descriptions | M | [#2256](https://github.com/pia-language/pia-lang/issues/2256) |

Sizes compare the steps with each other; they are not durations.

## Before you propose an ADR

- **Strongest guarantee by default.** A driver needs no `unsafe`. Each trusted fact is in the board map, and the profile's `trusted` limit names the modules that may have any.
- **No version numbers.** Every step adds a feature, so each goes to a minor release.
- **Deferred steps.** Memory lent to a device and interrupt handlers each get an ADR. Until then a driver polls and moves data through registers itself, and `Pia.Device` says so. Nothing claims to do either. Until step 4 a driver can write registers in the wrong order, as in any other language.
- **No workarounds in public APIs.** The prototype viewed a register as a slice of one element. The library's types hide that, and no signature shows an address.
- **Benchmarks.** None promised.

## Consequences

- The atomic view of a register is no longer needed, and the docs warn against `unsafe view` for devices.
- A driver can be moved to another board that has the same device by naming another map.
- The lowerings of `read` and `write` are trusted, as every volatile access is outside what LLVM's own semantics lets Pia prove. They are two lines each.
- Code under test can be given a pretend device only if it is generic over the record's operations. A concept for each device is left to its driver.

## Alternatives

- **A `volatile` modifier on types**, as in C. It is one more keyword, and it can be cast away or forgotten.
- **Atomic cells.** They work in practice today, and LLVM may still merge them.
- **A register block as a record laid over the address**, with offsets in attributes. It needs layout attributes that Pia lacks, and gives a driver nothing that a record of registers does not.
