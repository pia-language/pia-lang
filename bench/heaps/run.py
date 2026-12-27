#!/usr/bin/env python3
"""Pia's default heaps against glibc's malloc and TCMalloc (#2026).

Runs each case of driver.cc in the three programs, in turn so that a slow
minute of the machine falls on all of them, and prints a Markdown table of
the medians: nanoseconds for each object, and MiB resident.

    bazel build -c opt //bench/heaps:heaps_pia //bench/heaps:heaps_malloc \\
        //bench/heaps:heaps_tcmalloc
    python3 bench/heaps/run.py [--runs 5] [--only shift] [--out heaps.json]
"""
import argparse
import json
import os
import statistics
import subprocess
import sys

CASES = [
    ("a box made and dropped", "pair 10000000 1"),
    ("the same, 4 threads", "pair 5000000 4"),
    ("one of each of 64 types, made and dropped", "types 200000 1"),
    ("100,000 made, then dropped", "batch 100 100000 1"),
    ("the same, 4 threads", "batch 50 100000 4"),
    ("1,000,000 made, then dropped", "batch 5 1000000 1"),
    ("100 at a time to another thread, which drops them",
     "handoff 5000 100 1"),
    ("100,000 at a time to another thread", "handoff 40 100000 1"),
    ("half dropped by another thread, on lines being read",
     "beside 400 4096 40 1"),
    ("half dropped by another thread, on lines of their own",
     "beside 400 4096 40 0"),
    ("2M of one type, 2% stay, in groups of 4,096; 2M of another",
     "shift 2000000 4096 50"),
    ("the same, those that stay scattered one by one", "shift 2000000 1 50"),
]
PROGRAMS = ["pia", "malloc", "tcmalloc"]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--bin", default="bazel-bin/bench/heaps")
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("--only", default="", help="cases whose arguments hold this")
    ap.add_argument("--out", help="write every run as JSON here")
    args = ap.parse_args()
    # glibc's own restartable sequence keeps TCMalloc from its per-CPU caches.
    env = dict(os.environ, GLIBC_TUNABLES="glibc.pthread.rseq=0")
    runs = {}
    print("| Case | " + " | ".join(PROGRAMS) + " |")
    print("| --- |" + " ---: |" * len(PROGRAMS))
    for title, case in CASES:
        if args.only not in case:
            continue
        got = {p: [] for p in PROGRAMS}
        for _ in range(args.runs):
            for p in PROGRAMS:
                r = subprocess.run([os.path.join(args.bin, "heaps_" + p)]
                                   + case.split(), env=env, text=True,
                                   stdout=subprocess.PIPE)
                if r.returncode:
                    sys.exit(f"heaps_{p} {case} failed ({r.returncode})")
                got[p].append(json.loads(r.stdout))
        cells = []
        for p in PROGRAMS:
            ns = statistics.median(g["ns"] for g in got[p])
            mib = [statistics.median(m) for m in zip(*(g["mib"] for g in got[p]))]
            cells.append(f"{ns:.1f} ns, " + " / ".join(f"{m:.0f}" for m in mib)
                         + " MiB")
        print(f"| {title} (`{case}`) | " + " | ".join(cells) + " |", flush=True)
        runs[case] = got
    if args.out:
        with open(args.out, "w") as f:
            json.dump(runs, f, indent=1)


if __name__ == "__main__":
    main()
