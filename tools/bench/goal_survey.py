#!/usr/bin/env python3
"""The goal survey (#1142, ADR 0122 phase 0): which stage decides each goal
of the proof corpus, and what the encoder puts in the queries that reach Z3.

Verifies every file in corpus.txt with `piac --verify --goal-stats=<file>`
and sums the lines piac writes, one per goal:

    python3 tools/bench/goal_survey.py --piac bazel-bin/tools/piac/piac \\
        --out survey.json --summary survey.md

The proof benchmark records the same counts for each file it proves without
the proof cache, so CI's nightly run needs no second proof of the corpus:

    python3 tools/bench/goal_survey.py --from bench-1.json bench-2.json

It reports

  - the goals each stage decided: intervals, Presburger, a generic's proof,
    Lean, Z3, and those not proved;
  - for Z3's goals, where their quantifiers come from: none (ground), a
    theory's laws, spec definitions, quantifiers written in contracts, the
    encoder's own over data, or several of those (`law+spec`), with Z3's
    cost in each class;
  - how much was encoded: terms, quantifiers by origin, array reads and
    writes, uninterpreted applications, and the goals with products or bit
    operations.

The classes say what a stage ahead of Z3 would take before it is written: a
goal whose only quantifiers are laws is one a stage that instantiates laws
can decide, and array reads and writes are data the encoder flattened.
Everything here is a count that does not depend on the machine, so two runs
on one commit agree, and the nightly trends it (`records.py survey`).
"""
import argparse
import itertools
import json
import os
import platform
import subprocess
import sys
import tempfile

ORIGINS = ("law", "spec", "contract", "data")
STAGES = ("intervals", "presburger", "generic", "lean", "z3", "other",
          "unproved")
# Every set of origins a query's quantifiers can come from, fewest first.
CLASSES = ["ground"] + ["+".join(c) for n in range(1, len(ORIGINS) + 1)
                        for c in itertools.combinations(ORIGINS, n)]
COUNTS = ("terms", "asserts", "selects", "stores", "applies")


def stage(goal):
    """The stage that decided a goal."""
    if goal["status"] != "proved":
        return "unproved"
    method = goal["method"]
    if method in ("intervals", "presburger", "generic", "lean"):
        return method
    return "z3" if method == "smt" else "other"


def quantifier_class(query):
    """Where a query's quantifiers come from: `ground`, or its origins."""
    present = [o for o in ORIGINS if query["quantifiers"][o]]
    return "+".join(present) if present else "ground"


def empty():
    t = {"goals": 0, "encoded": 0, "nonlinear_goals": 0, "bit_goals": 0,
         "z3_cost": 0}
    t.update({"stage_" + s: 0 for s in STAGES})
    t.update({"z3_" + c: 0 for c in CLASSES})
    t.update({"z3_cost_" + c: 0 for c in CLASSES})
    t.update({"quantifiers_" + o: 0 for o in ORIGINS})
    t.update({c: 0 for c in COUNTS})
    return t


def tally(goals):
    """One file's totals from its goals."""
    t = empty()
    for g in goals:
        t["goals"] += 1
        s = stage(g)
        t["stage_" + s] += 1
        q = g.get("query")
        if not q:
            continue
        t["encoded"] += 1
        for o in ORIGINS:
            t["quantifiers_" + o] += q["quantifiers"][o]
        for c in COUNTS:
            t[c] += q[c]
        t["nonlinear_goals"] += 1 if q["nonlinear"] else 0
        t["bit_goals"] += 1 if q["bit_ops"] else 0
        if s == "z3":
            c = quantifier_class(q)
            t["z3_" + c] += 1
            t["z3_cost_" + c] += g["cost"]
            t["z3_cost"] += g["cost"]
    return t


def add(total, part):
    for k, v in part.items():
        total[k] += v


def read_goals(path):
    """The goals in a file piac's --goal-stats wrote; none if piac stopped
    before it proved anything."""
    if not os.path.exists(path):
        return []
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def run(proof_bench, piac, rel, jobs, iface):
    """The goals of one file, as piac's --goal-stats lines."""
    fd, path = tempfile.mkstemp(suffix=".jsonl")
    os.close(fd)
    cmd = [piac, "--verify", "--goal-stats=%s" % path, "--jobs=%d" % jobs,
           "--solver-rlimit=%d" % proof_bench.RLIMIT,
           "--solver-timeout=%d" % proof_bench.TIMEOUT_MS,
           "--iface-path=%s" % iface, os.path.basename(rel)]
    try:
        subprocess.run(cmd, capture_output=True, text=True,
                       cwd=os.path.join(proof_bench.ROOT, os.path.dirname(rel)))
        return read_goals(path)
    finally:
        os.unlink(path)


def surveyed(paths):
    """Each file's totals from proof_bench.py --out files."""
    per_file = {}
    for path in paths:
        with open(path) as f:
            for rel, row in json.load(f).get("files", {}).items():
                if "survey" in row:
                    per_file[rel] = row["survey"]
    return per_file


def share(part, whole):
    return "%.1f%%" % (100.0 * part / whole) if whole else "-"


def summary(total, files):
    z3 = total["stage_z3"]
    lines = ["## Goal survey", "",
             "%d goals in %d files." % (total["goals"], files), "",
             "| Decided by | Goals | Share |", "|---|---:|---:|"]
    for s in STAGES:
        lines.append("| %s | %d | %s |" % (
            s, total["stage_" + s], share(total["stage_" + s], total["goals"])))
    lines += ["", "| Z3's goals, by their quantifiers | Goals | Share | "
              "Share of Z3's cost |", "|---|---:|---:|---:|"]
    for c in CLASSES:
        if total["z3_" + c]:
            lines.append("| %s | %d | %s | %s |" % (
                c.replace("+", ", "), total["z3_" + c],
                share(total["z3_" + c], z3),
                share(total["z3_cost_" + c], total["z3_cost"])))
    lines += ["", "| Encoded, over %d queries | Count |" % total["encoded"],
              "|---|---:|"]
    for k in COUNTS:
        lines.append("| %s | %d |" % (k, total[k]))
    for o in ORIGINS:
        lines.append("| quantifiers from %s | %d |" % (o, total["quantifiers_" + o]))
    lines.append("| queries with a product of two terms | %d |" % total["nonlinear_goals"])
    lines.append("| queries with bit operations | %d |" % total["bit_goals"])
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--piac")
    ap.add_argument("--from", dest="reports", nargs="+", default=[],
                    metavar="FILE", help="sum proof_bench.py --out files "
                    "rather than proving the corpus")
    ap.add_argument("--corpus")
    ap.add_argument("--out", help="write the survey here, as JSON")
    ap.add_argument("--summary", help="append a Markdown table here")
    ap.add_argument("--host", default=platform.node())
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--only", action="append", default=[],
                    help="survey only the files whose path holds this text")
    args = ap.parse_args()
    if args.reports:
        per_file = surveyed(args.reports)
    elif args.piac:
        # Imported here: proof_bench.py imports this module for `tally`.
        import proof_bench
        piac = os.path.abspath(args.piac)
        listed = proof_bench.corpus(args.corpus or os.path.join(
            proof_bench.ROOT, "tools/bench/corpus.txt"))
        iface = proof_bench.interfaces(piac, listed)
        per_file = {}
        for rel in listed:
            if args.only and not any(o in rel for o in args.only):
                continue
            per_file[rel] = tally(run(proof_bench, piac, rel, args.jobs, iface))
            print("%-48s %5d goals, %5d by Z3" % (
                rel, per_file[rel]["goals"], per_file[rel]["stage_z3"]),
                flush=True)
    else:
        ap.error("give --piac to prove the corpus, or --from with reports")
    total = empty()
    for part in per_file.values():
        add(total, part)
    text = summary(total, len(per_file))
    print(text)
    if args.summary:
        with open(args.summary, "a") as f:
            f.write(text)
    if args.out:
        with open(args.out, "w") as f:
            json.dump({"host": args.host, "total": total, "files": per_file},
                      f, indent=1, sort_keys=True)
            f.write("\n")


if __name__ == "__main__":
    main()
