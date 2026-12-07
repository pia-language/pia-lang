#!/usr/bin/env python3
"""The micro benchmarks (ADR 0117): one operation at a time, in Pia, C++ and
Rust, each timed by the same Google Benchmark driver (bench/micro/driver.cc).

Runs every case of every program `bazel build //bench/micro/...` made, as
named by each package's cases.h, and reports per operation:

* real_ns_per_item and cpu_ns_per_item: the median of --repetitions
  repetitions, each at least --min-time seconds of timed work, from Google
  Benchmark's JSON. They depend on the machine, so they trend.
* instructions_per_item: cachegrind's instruction count over the timed
  operations alone (`MICRO_COUNT=1`, `--instr-at-start=no`, the driver's
  client requests around each timed region), over a fixed iteration count,
  divided by the operations done. It does not depend on the machine's load.
  Counted at sizes up to --count-max-n, and skipped where valgrind is
  missing (macOS).
* with --counters, hw_<event>_per_item for the CPU's hardware counters over the
  same timed region as the clock (`MICRO_PERF=1`, bench/micro/counters.h):
  cycles, instructions, branch_misses, l1d_misses, llc_misses and
  dtlb_misses, the median over the repetitions. Linux needs a machine that
  exposes its PMU (most cloud VMs do not); macOS needs sudo.

Each case and size runs in its own process, so no process makes more maps
than Pia's default heap has address space for (#945). A case that fails
(`micro_fail`) is reported as failed, never timed.

    bazel build -c opt //bench/micro/...
    python3 tools/bench/micro_bench.py --bazel-bin bazel-bin \\
        --out micro.json --summary micro.md

Exit status: 0 when every case ran, 1 when one failed, 2 on a usage error.
"""
import argparse
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MICRO = os.path.join(ROOT, "bench", "micro")
# The programs a benchmark has when its cases.h names none.
LANGS = ["pia", "cpp", "rust"]

CASE = re.compile(r"^MICRO_CASE\((\w+),\s*(.+)\)\s*$", re.M)
SIZES = re.compile(r"^MICRO_SIZES\(([^)]*)\)\s*$", re.M)
PROGRAMS = re.compile(r"^MICRO_LANGS\(([^)]*)\)\s*$", re.M)


def benchmarks():
    """Each benchmark package's cases, sizes and programs, from its cases.h.

    A benchmark's programs are `<name>_<lang>` for each language its
    MICRO_LANGS line names, Pia's first: bench/micro/hash_map compares one
    Pia map with several C++ maps, each its own program."""
    out = {}
    for name in sorted(os.listdir(MICRO)):
        path = os.path.join(MICRO, name, "cases.h")
        if not os.path.isfile(path):
            continue
        with open(path, encoding="utf-8") as f:
            text = f.read()
        sizes = SIZES.search(text)
        langs = PROGRAMS.search(text)
        out[name] = {
            "langs": [l.strip() for l in langs.group(1).split(",")] if langs else LANGS,
            "cases": [m.group(1) for m in CASE.finditer(text)],
            "sizes": [int(s) for s in sizes.group(1).split(",")] if sizes else [],
        }
    return out


def host_label():
    if sys.platform == "darwin":
        chip = subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"],
                              stdout=subprocess.PIPE, text=True, check=False)
        return chip.stdout.strip() or "macOS " + platform.machine()
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as cpuinfo:
            for line in cpuinfo:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.machine()


def time_case(exe, case, lang, n, args, tmp):
    """The median and coefficient of variation of one case at size n, and
    its hardware counters per operation with --counters."""
    out = os.path.join(tmp, "%s_%s_%d.json" % (case, lang, n))
    env = dict(os.environ, MICRO_PERF="1") if args.counters else None
    proc = subprocess.run(
        [exe, "--benchmark_filter=^%s/%s/%d$" % (case, lang, n),
         "--benchmark_min_time=%gs" % args.min_time,
         "--benchmark_repetitions=%d" % args.repetitions,
         "--benchmark_report_aggregates_only=true",
         "--benchmark_format=json", "--benchmark_out=" + out],
        stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, check=False,
        env=env)
    if proc.returncode != 0 or not os.path.exists(out):
        return {"failed": proc.stderr.strip()[-500:] or "exit %d" % proc.returncode}
    with open(out, encoding="utf-8") as f:
        runs = json.load(f)["benchmarks"]
    row = {}
    for b in runs:
        if b.get("error_occurred"):
            return {"failed": b.get("error_message", "error")}
        items = b.get("items_per_iteration", 1) or 1
        scale = {"ns": 1, "us": 1e3, "ms": 1e6, "s": 1e9}[b.get("time_unit", "ns")]
        if b.get("aggregate_name") == "median":
            row["real_ns_per_item"] = b["real_time"] * scale / items
            row["cpu_ns_per_item"] = b["cpu_time"] * scale / items
            for k, v in b.items():
                if k.startswith("hw_") and k.endswith("_per_item"):
                    row[k] = v
        elif b.get("aggregate_name") == "cv":
            row["cv"] = b["real_time"]
    return row


def count_case(valgrind, exe, case, lang, n, tmp):
    """Instructions per operation over the timed region, or None."""
    # A fixed batch: enough operations to make the count stable, and few
    # enough maps for Pia's heap under Valgrind (#945).
    iters = max(2, min(4, 64000 // n))
    out = os.path.join(tmp, "cg.out")
    proc = subprocess.run(
        [valgrind, "--tool=cachegrind", "--cache-sim=no", "--instr-at-start=no",
         "--cachegrind-out-file=" + out, exe,
         "--benchmark_filter=^%s/%s/%d$" % (case, lang, n),
         "--benchmark_min_time=%dx" % iters],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False,
        env=dict(os.environ, MICRO_COUNT="1"))
    if proc.returncode != 0 or "ERROR OCCURRED" in proc.stdout:
        return {"failed": proc.stdout.strip()[-500:]}
    m = re.search(r"I\s+refs:\s+([\d,]+)", proc.stdout)
    if not m:
        return {"failed": "no instruction count"}
    return {"instructions_per_item": int(m.group(1).replace(",", "")) / float(n * iters)}


def measure(args):
    valgrind = None if args.no_count else shutil.which("valgrind")
    report = {"host": host_label(), "repetitions": args.repetitions,
              "min_time_s": args.min_time, "benchmarks": {}}
    failed = False
    with tempfile.TemporaryDirectory() as tmp:
        for name, bench in benchmarks().items():
            if args.only and name not in args.only:
                continue
            rows = {}
            for lang in bench["langs"]:
                exe = os.path.join(args.bazel_bin, "bench", "micro", name, "%s_%s" % (name, lang))
                if not os.path.exists(exe):
                    continue
                for case in bench["cases"]:
                    for n in bench["sizes"]:
                        key = "%s/%s/%d" % (case, lang, n)
                        row = {} if args.no_time else time_case(exe, case, lang, n, args, tmp)
                        if valgrind and n <= args.count_max_n and "failed" not in row:
                            row.update(count_case(valgrind, exe, case, lang, n, tmp))
                        if "failed" in row:
                            failed = True
                            print("%s %s: failed: %s" % (name, key, row["failed"]),
                                  file=sys.stderr)
                        else:
                            print("%s %s: %s" % (name, key, row), file=sys.stderr)
                        rows[key] = row
            report["benchmarks"][name] = rows
    return report, failed


def summary(report):
    lines = ["## Micro benchmarks", "",
             "Host: %s. Time is the median of %d repetitions of at least %g s each; "
             "instructions count the timed operations alone, under cachegrind." % (
                 report["host"], report["repetitions"], report["min_time_s"]), ""]
    for name, rows in report["benchmarks"].items():
        langs = []
        for k in rows:
            if k.split("/")[1] not in langs:
                langs.append(k.split("/")[1])
        lines += ["### %s" % name, "",
                  "| Case | n | " + " | ".join("%s ns" % l for l in langs) + " | " +
                  " | ".join("%s instructions" % l for l in langs) + " |",
                  "| --- | ---: |" + " ---: |" * (2 * len(langs))]
        keys = sorted({(k.split("/")[0], int(k.split("/")[2])) for k in rows},
                      key=lambda x: (x[0], x[1]))
        for case, n in keys:
            cells = []
            for metric, fmt in (("real_ns_per_item", "%.1f"), ("instructions_per_item", "%.0f")):
                for lang in langs:
                    row = rows.get("%s/%s/%d" % (case, lang, n), {})
                    cells.append("failed" if "failed" in row else
                                 (fmt % row[metric]) if metric in row else "")
            lines.append("| %s | %d | %s |" % (case, n, " | ".join(cells)))
        lines.append("")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--bazel-bin", default=os.path.join(ROOT, "bazel-bin"))
    parser.add_argument("--only", action="append", default=[],
                        help="run only this benchmark (repeatable)")
    parser.add_argument("--repetitions", type=int, default=3)
    parser.add_argument("--min-time", type=float, default=0.2,
                        help="seconds of timed work per repetition")
    parser.add_argument("--count-max-n", type=int, default=65536,
                        help="count instructions at sizes up to this")
    parser.add_argument("--no-count", action="store_true")
    parser.add_argument("--no-time", action="store_true")
    parser.add_argument("--counters", action="store_true",
                        help="also read the CPU's hardware counters (MICRO_PERF=1)")
    parser.add_argument("--out", help="write the JSON report here")
    parser.add_argument("--summary", help="write a Markdown summary here")
    parser.add_argument("--list-programs", action="store_true",
                        help="print each program's path under bazel-bin, one a line, and stop")
    args = parser.parse_args()
    if args.list_programs:
        for name, bench in benchmarks().items():
            for lang in bench["langs"]:
                print("bench/micro/%s/%s_%s" % (name, name, lang))
        return 0
    report, failed = measure(args)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2, sort_keys=True)
            f.write("\n")
    text = summary(report)
    if args.summary:
        with open(args.summary, "a", encoding="utf-8") as f:
            f.write(text + "\n")
    print(text)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
