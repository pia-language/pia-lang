#!/usr/bin/env python3
"""What pia-check cannot settle yet, file by file, held to a list.

Proves every file of the corpus below, has pia-check read each core file, and
compares what it leaves open with tools/pia-check/gaps.json:

    python3 tools/pia-check/gaps.py --piac bazel-bin/tools/piac/piac \\
        --check bazel-bin/tools/pia-check/pia-check

Twelve counts are kept for a file, each the number on a line of pia-check's
report (docs/verifier.md, "The contract checker"), and a count of 0 is left
out:

* goals: goals that ask for something no rule says yet
* promises: promises that calls rely on, of a function whose goals are not
  known to claim them
* calls: calls not known to assume a contract of what they pass and get back
* lengths: calls not known to pass, or to get back, slices of one length where
  that is taken for so
* contracts: what calls rely on that the types and the code do not say
* asks: preconditions of functions proved another way, or read at two widths,
  that a contract of theirs is not known to ask of a call
* entries: preconditions in a contract, which the goals of its function may
  assume, that no `requires` in its code is known to ask of a call
* meanings: what a function in a specification is taken to mean that its code
  is not known to give
* facts: facts that goals assume on the compiler's word
* instances: instances not known to run the code that was proved
* spreads: what a parallel loop reads or writes that may be another iteration's
* states: operations that may change a module's state, which the proof does not
  forget

A count above the list's is a new gap, and so is a listed file that piac no
longer proves or pia-check refuses. Files that the list does not have are
named and fail nothing. `refused` in the list names the files that have no
core file pia-check accepts, most of them tests of goals that fail; they are
not run. `--write` writes the list from this run, which also tries those
again. A fall in a count is reported, and `--write` keeps it.

Exit status: 0 with no new gap, 1 with one, 2 on a usage error. CI runs this
each night (.github/workflows/ci.yml, "checker gaps (Linux)").
"""
import argparse
import concurrent.futures
import glob
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools", "bench"))
LIST = os.path.join(ROOT, "tools", "pia-check", "gaps.json")
CORPUS = [
    "tests/verify/*.pia",
    "lib/Pia/Core/*.pia",
    "lib/Pia/Core/Algo/*.pia",
    "lib/Pia/Math/*.pia",
]
# The end of the report's line for each count (tools/pia-check/pia-check.pia).
LINES = {
    "goals": "more ask for something that no rule here says yet",
    "promises": "more are of a function whose goals are not known to claim them",
    "calls": "more are not known to",
    "lengths": "more may not, for all that the rules here show",
    "contracts": "more say something else, such as what a result is of what a call is given",
    "asks": "more may ask for less",
    "entries": "more may be more than a call is asked for",
    "meanings": "more are not known to be",
    "facts": "more are taken on the compiler's word",
    "instances": "more instances are taken to, on the compiler's word",
    "spreads": "more may be of what another iteration writes, for all that the rules here show",
    "states": "more operations may change a module's state that the proof takes to be as it was",
}
# Only a file with an instance, with a parallel loop, or with such an operation
# has these.
MAY_LACK = {"instances", "spreads", "states"}
SETTLED = {}  # the goals of each file that the rules settle, for the summary
LIMIT_S = 300  # for one file; a run of them all takes three minutes on four cores


def read(report):
    """The counts of one report of pia-check, or None if a line is missing,
    as when it refused the file."""
    counts = {}
    for name, words in LINES.items():
        m = re.search(r"^(\d+) %s$" % re.escape(words), report, re.M)
        if not m and name not in MAY_LACK:
            return None
        counts[name] = int(m.group(1)) if m else 0
    return counts


def compare(listed, found):
    """What is worse than the list, what is better, and what it lacks: three
    lists of lines. `found` maps each file run to its counts, or to None."""
    worse, better, new = [], [], []
    for rel in sorted(set(listed) | set(found)):
        was, now = listed.get(rel), found.get(rel)
        if was is None:
            if now is not None:
                gaps = ", ".join("%d %s" % (n, k) for k, n in now.items() if n)
                new.append("%s: %s" % (rel, gaps or "no gap"))
            continue
        if rel not in found:
            better.append("%s: no longer in the corpus" % rel)
            continue
        if now is None:
            worse.append("%s: no core file that pia-check accepts" % rel)
            continue
        for name in LINES:
            a, b = was.get(name, 0), now[name]
            if a != b:
                (worse if b > a else better).append("%s: %s %d, listed %d" % (rel, name, b, a))
    return worse, better, new


def measure(piac, check, ifaces, scratch, rel):
    """The counts of one file, or None when it gives no core file that
    pia-check accepts."""
    core = os.path.join(scratch, rel.replace("/", "_") + ".core")
    try:
        # A file may have goals that fail, or skip some, and still be one that
        # pia-check accepts, so its verdict counts and not piac's.
        subprocess.run([piac, "--verify", "--no-lint", "--jobs=1", "--iface-path=" + ifaces,
                        "--core-file=" + core, os.path.basename(rel)],
                       cwd=os.path.join(ROOT, os.path.dirname(rel)),
                       capture_output=True, timeout=LIMIT_S)
        if not os.path.exists(core):
            return None
        q = subprocess.run([check, core], capture_output=True, text=True, timeout=LIMIT_S)
        counts = read(q.stdout) if q.returncode == 0 else None
        m = re.search(r"^(\d+) goals ask what the rules", q.stdout, re.M)
        if counts and m:
            SETTLED[rel] = int(m.group(1))
        return counts
    except subprocess.TimeoutExpired:
        return None
    finally:
        if os.path.exists(core):
            os.unlink(core)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--piac", required=True)
    ap.add_argument("--check", required=True, help="the pia-check to ask")
    ap.add_argument("--list", default=LIST)
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--write", action="store_true", help="write the list from this run")
    ap.add_argument("--summary", help="append the outcome to this file")
    args = ap.parse_args()
    piac, check = os.path.abspath(args.piac), os.path.abspath(args.check)
    for tool in (piac, check):
        if not os.access(tool, os.X_OK):
            ap.error("%s does not run" % tool)

    from proof_bench import interfaces  # the library's, in the order it needs
    listed = json.load(open(args.list)) if os.path.exists(args.list) else {}
    refused = set(listed.get("refused", []))
    files = [os.path.relpath(f, ROOT) for c in CORPUS for f in sorted(glob.glob(os.path.join(ROOT, c)))]
    chosen = files if args.write else [f for f in files if f not in refused]
    library = [os.path.relpath(f, ROOT)
               for f in glob.glob(os.path.join(ROOT, "lib", "Pia", "**", "*.pia"), recursive=True)]
    ifaces = interfaces(piac, library + files)
    was = listed.get("files", {})
    with tempfile.TemporaryDirectory(prefix="gaps.") as scratch:
        def one(rel):
            return measure(piac, check, ifaces, scratch, rel)
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            found = dict(zip(chosen, pool.map(one, chosen)))
        # A goal that the wall clock stopped on a busy machine is tried once
        # more, with nothing beside it.
        for rel in chosen:
            if found[rel] is None and rel in was:
                found[rel] = one(rel)

    worse, better, new = compare(was, found)
    total = {k: sum(c[k] for c in found.values() if c) for k in LINES}
    settled = sum(SETTLED.values())
    out = ["%d files read, %d with no gap; %d of %d goals settled; left open: %s" % (
        sum(c is not None for c in found.values()),
        sum(c is not None and not any(c.values()) for c in found.values()),
        settled, settled + total["goals"],
        ", ".join("%d %s" % (n, k) for k, n in total.items()))]
    for title, lines in (("New gaps", worse), ("Fewer gaps than listed", better),
                         ("Not in the list", new)):
        if lines:
            out += ["", title + ":"] + ["  " + line for line in lines]
    print("\n".join(out))
    if args.summary:
        with open(args.summary, "a") as f:
            f.write("### Checker gaps\n\n```\n%s\n```\n" % "\n".join(out))
    if args.write:
        with open(args.list, "w") as f:
            json.dump({"files": {r: {k: n for k, n in c.items() if n}
                                 for r, c in sorted(found.items()) if c is not None},
                       "refused": sorted(r for r, c in found.items() if c is None)}, f, indent=1)
            f.write("\n")
        return 0
    if worse:
        print("\nA rule was lost, or the core file says less than it did. Mend it, or, where the "
              "gap is meant,\nwrite the list again with --write in the pull request that says why.")
    return 1 if worse else 0


if __name__ == "__main__":
    sys.exit(main())
