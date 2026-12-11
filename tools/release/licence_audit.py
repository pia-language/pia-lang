#!/usr/bin/env python3
"""The licence audit a release tag needs (ADR 0080, section 1).

Reads, on stdin, the targets the released binaries depend on, as
`bazel cquery --notool_deps 'deps(//tools/piac + //tools/pia +
//tools/pia-lsp)' --output=label` prints them, and checks every external repository among
them against tools/release/licences.json. It fails when a repository is
not in the table, so a new dependency must state its licence, and when any
licence in the table is a GPL that `exceptions` does not explain. Prints
the table of what it found.

It reads cquery's, not query's, because query takes every branch of a
select: it lists LLVM libc's full-build Linux headers, which the build never
compiles. Tools that run during the build, such as m4 for a configure step,
are left out by --notool_deps; nothing of theirs is in a binary.
"""

import json
import re
import sys
from pathlib import Path

TABLE = Path(__file__).with_name("licences.json")
GPL = re.compile(r"\bA?L?GPL\b|\bGPL-")


def repo_of(package: str) -> str | None:
    """`@llvm-project//llvm` -> `llvm-project`; `@@zlib+//` -> `zlib`."""
    m = re.match(r"^@@?([^/]+)//", package.strip())
    if not m:
        return None
    # Canonical names carry the module's `+`, and extensions' `+ext+name`.
    name = m.group(1).split("+")[-1] or m.group(1).split("+")[0]
    # A downloaded tool's repository names its version and platform:
    # `cmake-3.31.12-linux-x86_64` -> `cmake`.
    return re.sub(r"-\d.*$", "", name)


def main() -> int:
    table = json.loads(TABLE.read_text())
    linked, exceptions = table["linked"], table["exceptions"]
    repos = sorted({r for r in map(repo_of, sys.stdin) if r})
    failures = []
    for repo in repos:
        licence = linked.get(repo)
        if licence is None:
            failures.append(f"{repo}: not in {TABLE.name}; add its licence")
        print(f"{repo}: {licence or '?'}")
    for name, licence in {
        **linked, **table["fetched"], **table.get("vendored", {})
    }.items():
        if GPL.search(licence) and name not in exceptions:
            failures.append(f"{name}: {licence}, which no exception explains")
    for name in exceptions:
        print(f"exception {name}: {linked.get(name)}: {exceptions[name]}")
    for f in failures:
        print(f"licence audit: {f}", file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
