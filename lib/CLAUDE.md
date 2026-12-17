# Working in lib/: the standard library

These rules add to the root [CLAUDE.md](../CLAUDE.md), which still applies, the design gaps first. The map for this tree is [lib/CODEMAP.md](CODEMAP.md): its first section says where each kind of change starts, and the rest lists every module.

- **You do not need the compiler's source.** Prove with a prebuilt piac (`B=$(tools/cloud/fetch-piac.sh)`, or `--branch <b>` for the piac CI built for a branch) and prototype in `$B/pia repl` before writing a module. Do not read `src/` to learn the language: load the `pia-language` skill, and copy from `tests/verify/<feature>.pia`.
- **Outline big modules before you open them.** `Pia.Mem` holds files of 1,500 to 6,400 lines (`BtreePools.pia`, `HashMap.pia`, `BtreeMap.pia`, `SparseHash.pia`). Run `python3 tools/codemap/outline.py --grep <word> <file>` and read only the lines it names.
- **A module comes with its tests and docs.** Each module is a `pia_library` in the `BUILD.bazel` beside it, with a goal-count test `tests/std/<module>.pia` and an importer or run test in `tests/std/Inputs`. A new module gets a line in `lib/CODEMAP.md` and a row in `docs/library.md`.
- **A compiler bug you hit here is P0**, filed with a minimal reproduction before you go on (the root's design gaps).
- **Slow or memory-hungry proofs call for a theory** between the layers, not only a smaller goal: the `pia-theories` and `pia-fast-proofs` skills.

**A sparse checkout for library work.** A library thread can leave the compiler's source out of its working tree (227 files, about 95,000 lines), so searches and listings stay in its area. `tools/precheck.sh` still passes: the codemap check reads git's index, and the docs and skills checks need only `src/syntax`:

```sh
git sparse-checkout set --no-cone '/*' '!/src/*' '/src/syntax/' '/src/CODEMAP.md' '!/third_party/'
git sparse-checkout disable   # back to the whole tree
```
