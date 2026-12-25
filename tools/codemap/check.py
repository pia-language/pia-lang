#!/usr/bin/env python3
"""Checks that the codemaps still describe the repository.

    python3 tools/codemap/check.py [--root DIR]

The map is four files, so that a thread reads only its area's part:
CODEMAP.md at the root, and src/CODEMAP.md, lib/CODEMAP.md and
tools/CODEMAP.md. They are checked together, and every path in them is
written from the repository root. It fails when
- a tracked file under src/, lib/ or tools/ (other than BUILD.bazel and the
  area's own CODEMAP.md and CLAUDE.md) is named in none of the maps,
- a directory under tests/, examples/ or skills/ is not named,
- an ADR in docs/adr/ has no mention of its number,
- a repository path written in `backticks` in a map does not exist,
- a pia_library under lib/ is not in //lib:library, the folder of proved
  modules that a toolchain ships (ADR 0138), or something there is not one.

A name counts if it appears as a path, or as a brace group such as
`src/syntax/Lexer.{h,cpp}` or `tests/verify/{bump,pool}.pia`. The check is
textual and needs no Bazel, so it runs in seconds in CI and in any session.
"""

import argparse
import itertools
import os
import re
import subprocess
import sys

COVERED_FILES = ("src/", "lib/", "tools/")
COVERED_DIRS = ("tests", "examples", "skills")
MAPS = ("CODEMAP.md", "src/CODEMAP.md", "lib/CODEMAP.md", "tools/CODEMAP.md")
# Files an area keeps for agents, which the maps point at rather than list.
AGENT_FILES = ("BUILD.bazel", "CODEMAP.md", "CLAUDE.md")
PATH_ROOTS = ("src/", "lib/", "tools/", "tests/", "examples/", "skills/", "docs/",
              "grammar/", "editors/", "third_party/", ".github/", ".claude/")


def expand(token):
    """`a/{b,c}.h` -> [`a/b.h`, `a/c.h`]; several groups multiply out."""
    parts = re.split(r"\{([^{}]*)\}", token)
    fixed, groups = parts[0::2], [g.split(",") for g in parts[1::2]]
    out = []
    for combo in itertools.product(*groups):
        s = fixed[0]
        for g, f in zip(combo, fixed[1:]):
            s += g + f
        out.append(s)
    return out


def mentioned_paths(text):
    names = set()
    for tok in re.findall(r"`([^`\s]+)`", text):
        tok = tok.rstrip(".,:;")
        for p in expand(tok):
            names.add(p.rstrip("/"))
    return names


def tracked(root):
    out = subprocess.run(["git", "ls-files"], cwd=root, capture_output=True, text=True, check=True)
    return [l for l in out.stdout.splitlines() if l]


def unshipped(root, files):
    """What the deps of //lib:library lack of lib/'s pia_library targets, and
    what they name that is none."""
    labels = set()
    for f in files:
        if f.startswith("lib/") and f != "lib/BUILD.bazel" and f.endswith("/BUILD.bazel"):
            with open(os.path.join(root, f), encoding="utf-8") as b:
                for name in re.findall(r'^pia_library\(\n\s*name = "([^"]+)"', b.read(), re.M):
                    labels.add(f"//{os.path.dirname(f)}:{name}")
    with open(os.path.join(root, "lib/BUILD.bazel"), encoding="utf-8") as b:
        shipped = set(re.findall(r'"(//lib/[^"]+:[^"]+)"', b.read()))
    return ([f"not in //lib:library (lib/BUILD.bazel): {l}" for l in sorted(labels - shipped)] +
            [f"in //lib:library, but no pia_library: {l}" for l in sorted(shipped - labels)])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=os.path.join(os.path.dirname(__file__), "..", ".."))
    args = ap.parse_args()
    root = os.path.abspath(args.root)
    text = ""
    for m in MAPS:
        with open(os.path.join(root, m), encoding="utf-8") as f:
            text += f.read() + "\n"
    names = mentioned_paths(text)
    files = tracked(root)
    known = set(files)
    for f in files:
        d = os.path.dirname(f)
        while d:
            known.add(d)
            d = os.path.dirname(d)
    problems = []

    for f in files:
        if f.startswith(COVERED_FILES) and os.path.basename(f) not in AGENT_FILES and f not in names:
            problems.append(f"not in any codemap: {f}")

    dirs = sorted({os.path.dirname(f) for f in files})
    for d in dirs:
        top = d.split("/")[0]
        depth = d.count("/")
        if top in COVERED_DIRS and depth == 1 and d not in names:
            problems.append(f"directory not in any codemap: {d}")

    for f in files:
        m = re.match(r"docs/adr/(\d{4})-", f)
        if m and not re.search(r"\b%s\b" % m.group(1), text):
            problems.append(f"ADR not in any codemap: {f}")

    for p in sorted(names):
        if p.startswith(PATH_ROOTS) and "*" not in p and "<" not in p and "NNNN" not in p:
            # Against git's index, not the disk, so that a sparse checkout
            # (lib/CLAUDE.md) passes while it leaves most of src/ out.
            if p not in known and not os.path.exists(os.path.join(root, p)):
                problems.append(f"a codemap names a path that does not exist: {p}")

    problems += unshipped(root, files)

    if problems:
        print("\n".join(problems))
        print(f"\n{len(problems)} problem(s). Update the codemap for its area (CODEMAP.md, section 7, says which).")
        return 1
    print("The codemaps cover the repository.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
