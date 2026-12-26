# 138. coal builds Pia packages, and links only modules whose every goal has a signed proof

Date: 2026-12-25

Status: Accepted (2026-12-25, Dean, on the design doc's three questions). Tracks [#1458](https://github.com/pia-language/pia-lang/issues/1458). Builds on [ADR 0115](0115-proofs-keyed-by-their-queries.md) (goals, verdicts and manifests, and the check that gates an object) and [ADR 0111](0111-signed-provenance-for-modules.md) (keys and signatures). The design doc with the diagrams and the worked example is "coal: build proved Pia packages".

## Context

Building a Pia program of more than one module takes Bazel and this repository's rules, or a sequence of `piac` runs by hand. Bazel is a lot to ask of someone with two files, and by hand it is easy to leave out the step that matters: `piac --emit=goals --as-obj` compiles a module before its goals are solved, and until #1690 `piac --link` accepted the result.

Dean asked (2026-12-15) for Pia's own build tool, like cargo or lake: **coal**, "COAL Orders, Assembles and Links". It is written in Pia, ships in the toolchain in the next minor release, and owns the gate that lets a module be linked. Bazel stays beside it, and in the long run becomes the CI system that calls it.

The steps were run by hand on `tally`, a word counter of two modules that imports `Pia.Core.Ascii`. On 4 cores the 39 goals solve in 0.01 s and the link takes 0.06 s. Encoding takes about 0.9 s a module, nearly all of it a fixed cost per run of `piac`, since compiling `Tally.Count` directly to an object takes 0.04 s. After a second function was added to `Tally.Count`, 5 of its 9 goals were byte-identical to goals already solved.

## Decision

1. **A package is a folder with a `coal.toml`.** A module's path is its name: `src/Tally/Count.pia` holds `Tally.Count`. The file holds what a person decides, and nothing that coal can find out:

   ```toml
   [package]
   name = "tally"
   version = "0.1.0"
   modules = "Tally"        # every module here is Tally or Tally.*
   main = "Tally.Main"

   [dependencies]
   geometry = { path = "../geometry" }
   codec = { git = "https://example.org/codec", tag = "v1.2.0" }
   ```

   Two packages whose `modules` prefixes overlap are an error before anything compiles. Each `--allow-unproved` a package needs is an entry with a reason, and every build prints them. It is TOML rather than a `package.pia` (Dean, 2026-12-25), as `pia-trust.toml` is, so tools can read and edit it, and coal knows what to build before it compiles anything.

2. **Dependencies are local folders and pinned git commits** (Dean, 2026-12-25). `coal.lock` records the toolchain's version and, for each git dependency, the commit and the SHA-256 of its source tree. `coal build` never moves a pin, and stops when fetched source does not match its hash; `coal update` moves pins. A dependency arrives as source and is proved here. There is no registry.

3. **The build runs `piac` and `pia-solve` as programs.** For each module, after the interfaces it imports exist:
   - `piac --emit=imports`, which is new, lists the imports, so coal has no Pia parser of its own;
   - `piac --emit=interface` writes the interfaces, and importers can start;
   - `piac --emit=goals --as-obj` writes the goal files, the signed manifest, and the object and bitcode, pending;
   - `pia-solve` decides the goals the store has no verdict for, and signs the verdicts;
   - the gate opens, and `piac --check-proofs` marks the object and bitcode checked;
   - `piac --link` optimises the program as one unit, and the C compiler links it.

4. **The gate is proved, and the link cannot go round it.** The gate's `ensures` says that it opens exactly when every goal in the manifest has a signed, proved verdict for that same goal. The link step takes a value of a `@sealed` type that only the gate makes. `piac --link` refuses pending bitcode by itself as well (#1690), so neither program relies on the other for this.

5. **Proofs made on a machine are signed by a key coal makes for that machine** (Dean, 2026-12-25). A person's machine has no builder key, and an unsigned verdict is one any program can write (ADR 0115, C4).
   - **Making it.** On first use coal makes the key pair ADR 0111 describes, readable by its owner only, outside any package. It gives the secret to `piac` and `pia-solve` as CI does, in `PIA_BUILDER_KEY`.
   - **Accepting it.** Until now no flag could add a key to those compiled into `piac`. `piac --check-proofs --local-key=<file.pub>` accepts one more key, for that run. Without the flag nothing changes.
   - **Saying so.** An object compiled with `--signer` names that key in its certificate, and `--check-proofs` takes only evidence sealed by the key named there. `pia-cert dump` shows it, `pia-cert check`, which every link passes, lists a key that is not a project builder's as a trusted item, and `pia-cert check --require-released` refuses an object that names one. So a build from a laptop is never taken for a release.
   - **What it protects.** It catches a verdict that was damaged, copied from another machine or written by a program without the key. It is no protection from someone who can read its owner's files.

6. **One store for the machine, addressed by content.** It keeps signed verdicts by goal hash and solver signature, checked objects and bitcode by the hash of everything `piac` was given, and interfaces the same way. A goal whose bytes and solver are unchanged is never solved again, after an edit or after a compiler upgrade. coal checks the hash of everything it reads back and builds a damaged entry again. Goal files are deleted once solved: one large library module's take 324 MB packed, and its verdicts 11 MB.

7. **The toolchain ships the library proved.** Today's download holds no library module, and proving the library is too much to ask of a user: the B+ tree benchmark alone took 729 s to build from clean. It gains the library's interfaces, objects and bitcode, `pia-solve` and coal, and one list of their hashes signed by CI's builder key. CI makes them through the same gate. The release root key (#1551) is not needed for this.

8. **Bazel's rules stay, and share the evidence.** Both sides read the same manifests and verdicts, in the canonical binary format Pia owns (#1549). Bazel builds the first coal; CI then has that coal build coal and compares the two, and checks that coal and Bazel accept and refuse the same modules. *As built:* `tools/coal/tests/self_test.sh`, a Bazel test. The first coal and the one it builds differ in how they are linked, so the test compares the second with a third that the second links.

9. **C code is in the package, named and trusted aloud** (C files and prebuilt libraries: Dean, 2026-12-25). An `[[c]]` entry in `coal.toml` names a C file or a prebuilt library (`.a`, `.o`) under the package's `c/`, and a reason. coal compiles the files, links both, and prints every entry at every build. A dependency's C code stops the build until the package being built names that dependency with `trust-c` and a reason, because C code can break what was proved of the Pia linked with it. What is in `c/` counts in the source hash of `coal.lock`. System libraries and shared ones cannot be named, so a program is linked from nothing that its packages do not hold but the C library.

## What coal proves

| Part | Proved |
| --- | --- |
| Gate | it opens exactly when every goal has a signed, proved verdict (prototype: 22 goals, 0.5 s) |
| Order | every module comes after all its imports, and a cycle is reported (prototype of the order: 11 goals, 0.14 s) |
| Store | the bytes handed back have the hash that was asked for |
| Readers | the `coal.toml`, lock and manifest readers stay in bounds on any input, and end |
| Processes | every process started is waited for, and its exit status looked at |

The operating system calls, and `piac` and the solver themselves, stay trusted, and the trust report lists them. (As first built, so did the C signature code in `piac`, HACL* and mldsa-native. coal now checks hashes and signatures with `Pia.Crypto`, proved against FIPS 180-4, FIPS 204 and RFC 8032 (Dean, 2026-12-25), and links no C library but the system's. Signing, which `piac` and `pia-cert` do, keeps the C.) coal does not make a proof stronger. It makes sure none is skipped.

## Implementation steps

1. A Pia `main` with arguments (#547), then starting processes and listing folders (#1697).
2. The binary manifest and verdict format, with a reader proved in Pia (#1549).
3. Hashes and signatures callable from Pia. *As built:* first by contract over the C code in `piac`, then in Pia itself, as `Pia.Crypto`.
4. `coal new`, `build`, `run` and `check` for a package with no dependencies: the TOML reader, order, store, gate and link, with `--emit=imports` and `--local-key`.
5. The proved library and coal in the toolchain download, on Linux and macOS. *As built:* the library is each module's interfaces, imports and bitcode, which is what coal links, so its objects are not shipped; and `pia-solve` is not either, because `piac --solve` is the same code.
6. `coal test`, `coal update`, and folder and git dependencies. *As built:*
   - A package's modules may import its own, those of the packages it names, and the library, so what a dependency depends on stays its own affair. Only the root package's `[[allow-unproved]]` entries count.
   - A package's source hash is a SHA-256 over the hash of each file and its path, in order, for `coal.toml` and everything in `src/` and `c/`. It is checked at every build, not only after a fetch.
   - A package from git cannot depend on a folder, which would be one on the machine that builds it.
   - `coal test` runs `piac --test` on each module under `tests/` and each under `src/` with an `@test` item. It links each with `piac --link --keep-symbols` of the modules it imports, which the gate let through. The signing key is not in a test's environment.
   - A module's `@embed` files are looked for in the folder its own file is in. A metaprogram can write an `@embed`, so coal does not list the files a module takes: a module that says `@embed`, or imports one that does, is keyed by the hash of every file in its package's `src/` and `tests/` that is not a module.

The public docs and the skill pack change with each step. All six are for the next minor release.

## How this holds against the ADR checklist

- **Strongest guarantee by default.** coal links nothing with an unproved goal. An `--allow-unproved` is named in `coal.toml` with its reason and printed by every build. The local key is accepted only where a flag names it, and the certificate records it.
- **Deferred steps.** A registry, and prebuilt modules from other publishers, wait for a later release: the registry by Dean's answer above, the modules for the trust policy (#1552). Without them a dependency is fetched as source and proved, which is the stronger form.
- **No workarounds in public APIs.** `coal.toml` lists no Pia files, flags or build order. It does list C code, because each piece is something a person decides to trust.
- **Like-for-like benchmarks.** Where coal's build times are published beside Bazel's or another language's tool, both start clean, or both from a warm store, and the page says which ([build-times.md](../build-times.md)).

## Consequences

- A Pia package builds with the toolchain download and a C compiler, and nothing else.
- coal is the first large Pia program that is a tool rather than a demo, so what it lacks in the library (processes, folders, TOML, hashing) becomes library work with proofs.
- The certificate gains a line that names the signer, so its format version goes up.
- `piac`'s fixed cost per run now shows, because coal runs it several times a module. If the cost is `piac` hashing its own executable, coal can measure the toolchain once and hand the hash along, but only if a wrong hash can do no more than make `--check-proofs` refuse.

## Alternatives

- **An unsigned local store**, trusted as `piac --proof-cache` is. Any program could write a verdict that the gate accepts.
- **No reuse of local proofs.** Safe, but every build would prove everything again.
- **`package.pia`.** More expressive, but it must be compiled and run before coal knows what to build.
- **A central registry**, such as npm, crates.io, PyPI or RubyGems. It concentrates risk with little reward (Dean, 2026-12-25). What a later release may add is an index that scrapes public repositories, where a build opts in by name to prebuilt modules that their publishers sign with their own keys, and an organisation disallows or revokes keys in its own policy ([#1874](https://github.com/pia-language/pia-lang/issues/1874)). It needs the trust policy (#1552) first. [ADR 0140](0140-whose-keys-coal-trusts.md) decides whose keys a build trusts.
