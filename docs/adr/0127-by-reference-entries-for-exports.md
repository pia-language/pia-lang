# 127. Exports that take large records `inout` get a by-reference entry

Date: 2026-12-09

Status: Accepted (Dean, 2026-12-10, after two-word slices, [ADR 0126](0126-slices-cross-pia-calls-as-two-words.md), were measured first)

## Context

An `inout` or `out` parameter that is not a buffer is a value: the callee hands its final value back after its result ([docs/codegen.md](../codegen.md#values-a-call-hands-back)). Once records are scalarised that is one argument and one result per field. Between a module's private functions, a large record already goes by reference (#1021, #1119: `src/codegen/ByReference.cpp`). Between modules it does not: an importer calls an export through its link symbol, `__pia$<module>$<name>` ([ADR 0039](0039-module-and-interface-syntax.md)), by value.

`Pia.Mem.Heap.take` and `give` take the heap `inout`, a record of about 1.3 KB. Every container on the default heap calls them from another module. Under callgrind (#1153), a 64-byte take and give pair costs about 2,640 instructions and 305 ns, against 6.7 ns for glibc's malloc and free. About 300 of those instructions are the heap's own work. The rest copy the heap's fields into the call's arguments and back out of its results, on both sides.

Dean asked for the fundamentals first: slices now cross Pia calls as two words ([ADR 0126](0126-slices-cross-pia-calls-as-two-words.md)), which shrank the heap record to 560 bytes and halved the pair, `take` from 671 to 328 instructions per call and `give` from 591 to 259 (B+ tree insert benchmark, 65,536 keys). The copies were still more than half of what was left, so this ADR goes ahead on top of it.

```mermaid
flowchart LR
  subgraph before["Today: by value"]
    A1["caller: heap fields in registers and stack"] -- "~160 arguments" --> B1["__pia$...$take"]
    B1 -- "~160 results" --> A1
  end
  subgraph after["This ADR: by reference"]
    A2["caller: heap in its own block"] -- "one pointer" --> B2["__pia$...$take$ref"]
    B2 -. "loads and stores only the fields it uses" .-> A2
    C2["C, function values, -O0 importers"] --> D2["__pia$...$take"] --> B2
  end
```

Three ways out were put to Dean on a decision card (2026-12-09): this one, an attribute that exports a function with its definition so importers inline it, and restructuring the heap so that `take` and `give` pass less. Inlining is a language feature with its own migration, and it grows every caller. Restructuring helps only the heap and bends its API around a codegen limit, which the house rules forbid.

## Decision

1. **Every export whose threaded values take more than 64 bytes gets a second entry**, its link symbol and `$ref`: the same function, with those values behind one `noalias`, `dereferenceable` pointer, laid out as the private by-reference convention lays them out (whole words, in parameter order). The by-value link symbol stays, and becomes a call to the `$ref` entry.
2. **The test is the signature alone** (`hasByReferenceEntry`). The exporting module and each importer decide it from the same interface types, so neither reads the other's code and no interface artifact changes.
3. **An optimised importer calls the `$ref` entry** wherever it calls the export directly, and keeps the record in a block of its own or of its frame, as it does for a private callee. A use of the export as a function value, and an importer built with `-O0`, call the by-value symbol. The exporting module makes the `$ref` entries at every optimisation level, and sends its own calls of the export to them, so recursion passes its own pointer on. A module built at any level links with an importer built at any level.
4. **C entry points do not change.** C callers keep the conventions in docs/codegen.md. Whole-program links (`pia_link`) internalise `$ref` entries with the other link symbols.

## Checklist

- **Strongest guarantee by default.** Unchanged: this is a calling convention below the proof. Both entries run the same proved body.
- **No version numbers in plans.** None.
- **Deferred steps.** None. The by-value entry stays because C and function values need it, not as a stage.
- **No workarounds in public APIs.** No API changes. The alternative that bent Heap's API was rejected.
- **Benchmarks do like-for-like work.** The numbers below are the same program before and after, against a malloc and free pair that does the same take and give.

## Consequences

- On top of two-word slices, under the B+ tree insert benchmark (65,536 keys, Linux x86_64, `-O3`), `take` itself goes from 328 to 112 instructions per call and `give` from 259 to 73. Measured before two-word slices, a 64-byte pair went from 2,640 instructions and 305 ns to 731 and 89 ns.
- Cheap Heap calls let LLVM inline `BtreeMap.resize` into the insert loop: inserting 1,000 keys runs about 40% faster, 65,536 keys about 4% more instructions (#1159; moving the pools onto `Pia.Mem.Nodes`, #1075, removes resize's growth path).
- glibc's malloc and free pair is still 7 to 17 ns. Most of what is left is the heap's own work and the caller's block traffic. A fast path inside the heap (#1153's second fix) can now be measured without the copies hiding it.
- The B+ tree insert benchmark improved only 3.6%: what remains there is the insert loop shuffling the scalarised pool fields on its own stack, which moving the pools onto `Pia.Mem.Nodes` (#1075) removes.
- An export with a large `inout` record has two symbols. Object files grow by one small function per such export.
- Tests: `tests/modules/by_reference_import.pia` checks the declarations and calls at `-O2` and `-O0` and the exporter's entries; `by_reference_import_run_test` and `by_reference_import_o0_run_test` run it from C, the importer built optimised and at `-O0` against the same optimised exporter.
