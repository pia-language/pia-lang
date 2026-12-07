#!/usr/bin/env python3
"""Runs clang-tidy on the C++ lines a change touches, as CI runs
`git clang-format` on them (#729, docs/style.md).

Usage: python3 tools/tidy/run.py [--base <commit>] [-- <bazel flags>...]

It lists the C++ files changed since --base (default: where HEAD left
origin/main), asks Bazel for clang-tidy's report on each through the
//tools/tidy:clang_tidy.bzl aspect, and prints only the diagnostics on lines
the change added or edited. A changed header is read through the .cpp
beside it, since clang-tidy needs a translation unit. It exits 1 when a
diagnostic is left, 0 otherwise.

The checks are in .clang-tidy. Silence one finding with `// NOLINT(<check>)`
on its line, with a comment saying why.

The reports come from the LLVM release the BuildBuddy toolchain compiles
with, so Bazel needs --config=rbe (CI) or --config=cloud (a cloud session).
With nothing after `--` it passes --config=cloud.
"""

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = (".c", ".cc", ".cpp")
HEADER = (".h", ".hpp")
# Only the compiler's own code: third_party is upstream's, and the tests'
# C++ harnesses are small and short-lived.
OWN = ("src/", "tools/")

# path:line:col: warning: message [check]
DIAGNOSTIC = re.compile(r"^(?P<path>[^:\s]+):(?P<line>\d+):(?P<col>\d+): "
                        r"(?P<kind>warning|error): (?P<text>.*)$")


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, check=True,
                          capture_output=True, text=True).stdout


def changed_lines(base):
    """Maps each C++ file the change touches to the line numbers it added or
    edited, in the new version."""
    diff = git("diff", "-U0", "--no-color", "--diff-filter=AM", base, "HEAD",
               "--", *[f"*{e}" for e in SOURCE + HEADER])
    lines, path = {}, None
    for row in diff.splitlines():
        if row.startswith("+++ "):
            path = row[6:] if row.startswith("+++ b/") else None
            continue
        m = re.match(r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@", row)
        if m and path:
            start, count = int(m.group(1)), int(m.group(2) or 1)
            lines.setdefault(path, set()).update(range(start, start + count))
    return {p: l for p, l in lines.items() if p.startswith(OWN) and l}


def translation_units(paths):
    """The source files clang-tidy reads to see every changed line: each
    changed source, and the source beside each changed header."""
    units = set()
    for path in paths:
        if path.endswith(SOURCE):
            units.add(path)
            continue
        stem = os.path.splitext(path)[0]
        for ext in SOURCE:
            if (ROOT / (stem + ext)).exists():
                units.add(stem + ext)
                break
    return sorted(units)


def reports(units, bazel_flags):
    """Builds the aspect's reports for `units` and returns their paths."""
    cmd = ["bazel", "build", *bazel_flags, "--keep_going",
           "--aspects=//tools/tidy:clang_tidy.bzl%clang_tidy",
           "--output_groups=clang_tidy",
           "--//tools/tidy:files=" + ",".join(units), "//src/...",
           "//tools/..."]
    print("+ " + " ".join(cmd), file=sys.stderr, flush=True)
    result = subprocess.run(cmd, cwd=ROOT)
    if result.returncode != 0:
        sys.exit(f"tidy: bazel build failed ({result.returncode})")
    bin_dir = Path(git("rev-parse", "--show-toplevel").strip()) / "bazel-bin"
    found = []
    for unit in units:
        found += bin_dir.glob(f"**/*.clang-tidy/{unit}.txt")
    return found


def normalise(path):
    """A diagnostic's path as a repository path, or None outside it."""
    path = path.removeprefix("./")
    if path.startswith("external/") or "/external/" in path:
        return None
    if not os.path.isabs(path):
        return path
    # The execroot differs by machine (/buildbuddy-execroot on BuildBuddy):
    # the repository path starts at the first of our top-level directories.
    starts = [at for at in (path.find("/" + p) for p in OWN) if at >= 0]
    return path[min(starts) + 1:] if starts else None


def findings(report_paths, lines):
    """Each diagnostic (with its notes) on a changed line, once."""
    seen, kept = set(), []
    for report in report_paths:
        block = None
        for row in report.read_text(errors="replace").splitlines():
            m = DIAGNOSTIC.match(row)
            if m and not m.group("text").startswith("note:"):
                block = None
                path = normalise(m.group("path"))
                line = int(m.group("line"))
                key = (path, line, m.group("col"), m.group("text"))
                if path in lines and line in lines[path] and key not in seen:
                    seen.add(key)
                    block = [f"{path}:{line}:{m.group('col')}: "
                             f"{m.group('kind')}: {m.group('text')}"]
                    kept.append(block)
                continue
            if block is not None:
                block.append(row)
    return kept


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--base", help="commit to diff against")
    parser.add_argument("bazel", nargs="*", help="flags for bazel build")
    args = parser.parse_args()
    base = args.base or git("merge-base", "origin/main", "HEAD").strip()
    lines = changed_lines(base)
    units = translation_units(lines)
    if not units:
        print("tidy: no changed C++ in src/ or tools/")
        return 0
    print(f"tidy: {len(units)} file(s): {', '.join(units)}", file=sys.stderr)
    found = findings(reports(units, args.bazel or ["--config=cloud"]), lines)
    for block in found:
        print("\n".join(block))
    if found:
        print(f"\ntidy: {len(found)} finding(s) on changed lines. Fix them, "
              "or put `// NOLINT(<check>)` and a why-comment on the line.")
        return 1
    print("tidy: no findings on changed lines")
    return 0


if __name__ == "__main__":
    sys.exit(main())
