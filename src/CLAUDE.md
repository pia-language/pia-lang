# Working in src/: the compiler

These rules add to the root [CLAUDE.md](../CLAUDE.md), which still applies. The map for this tree is [src/CODEMAP.md](CODEMAP.md): its first section says where each kind of change starts, and the rest lists every file.

- **Outline before you open.** `IRGen.cpp` (about 33,000 lines), `Verifier.cpp` (15,000), `Codegen.cpp` (4,700), `Parser.cpp` and `Session.cpp` are too big to read whole. Run `python3 tools/codemap/outline.py --grep <word> <file>` and read only the lines it names, or ask the `pia-locator` agent. Splitting them into files by concern is #1526; until then, this rule stands.
- **Build and test narrow targets.** Bazel builds LLVM, MLIR and Z3 from source, so a cold build takes a long time. Build and test one target, such as `bazel test --config=cloud //tests/verify:<stem>_test`; CI runs the rest. `src/syntax`, `src/meta` and `src/lsp` also compile with plain `g++ -std=c++17 -Isrc` for quick checks.
- **Claude Code cloud sessions can run Bazel** on BuildBuddy's executors (`--config=cloud`, set up by `tools/cloud/setup.sh`; needs `BUILDBUDDY_API_KEY` in the environment). Use it for narrow targets while you work; CI stays the merge gate.
- **C++ follows [docs/style.md](../docs/style.md):** the LLVM Coding Standards with MLIR naming, early returns, and comments that say why. CI runs `git clang-format` on the lines you changed.
- **Tests live beside the stage they check:** `tests/verify` for goals, `tests/irgen` for `--emit=mlir`, `tests/codegen`, `tests/parser`, `tests/modules` and the rest (the root CODEMAP's section 5). A grammar, keyword or prelude change ships a migration rule in `src/migrate/rules/` or a `no-migration:` line, as the root's house rules say.
