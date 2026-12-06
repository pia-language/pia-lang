#!/usr/bin/env python3
"""The compiler benchmark (ADR 0099, sections 2 and 3): what piac itself
costs, per phase, on stress inputs and a few real files.

    python3 tools/bench/compiler_bench.py --piac bazel-bin/tools/piac/piac \\
        --out compiler-bench.json --summary "$GITHUB_STEP_SUMMARY"

For each input (bench/compiler/gen.py's stress inputs and the files in
REAL below) it compiles to an object twice:

* natively with `piac --stats`, for the counts piac reports (MLIR ops after
  IRGen and after lowering, goals, LLVM instructions, object bytes), peak
  RSS, and each phase's wall time;
* under `valgrind --tool=callgrind`, for the instructions each phase
  retires: the inclusive cost of the function that runs it (parseProgram,
  meta::expand, irgen::generate, verify::verifyModule, lowerToCore and
  applyLowerings, lowerToLLVM and translate, emitObject). Both runs share a
  proof cache, which the first fills, so the second counts encoding goals,
  not Z3's search: solver cost is the proof benchmark's. Inputs run side
  by side (--jobs), each with its own cache.

It also counts the instructions of `piac --version` (startup, which once
cost 1.5 s in dyld, #120) and piac's size. Instruction counts need a piac
with symbols (bazel-bin's, not the stripped release) and valgrind, so
`--no-callgrind` skips them where either is missing.

--baseline compares with bench/compiler/baseline.json and prints what
moved; tools/bench/gate.py gates the result against tools/bench/gates.toml.
--write-baseline records this run as the baseline instead.

Exit status: 0 when every input compiled, 1 when one failed, 2 on a usage
error.
"""
import argparse
import concurrent.futures
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "bench", "compiler"))
import gen  # noqa: E402

BASELINE = os.path.join(ROOT, "bench", "compiler", "baseline.json")
# Code generation is pinned to the target's baseline CPU, as Bazel builds
# Pia (tools/piac/targets.bzl). Without it piac tunes for the runner's own
# CPU, and GitHub's Linux runners are Intel and AMD: an object for znver4 is
# 21% larger than one for an Intel CPU, and LLVM's work differs too (#779).
PINS = {("Linux", "x86_64"): ["--target=x86_64-unknown-linux-gnu", "--cpu=x86-64-v3"],
        ("Darwin", "arm64"): ["--target=arm64-apple-macosx14.0.0", "--cpu=apple-m1"]}
PIN = PINS.get((platform.system(), platform.machine()), [])
# Real files: small enough for callgrind, and each self-contained.
REAL = ["tests/verify/lambda_captures.pia"]
# Each phase, as the functions whose inclusive cost is the phase's.
PHASES = {
    "parse": [r"pia::syntax::parseProgram\("],
    "expand": [r"pia::meta::expand\("],
    "irgen": [r"pia::irgen::generate\("],
    "verify": [r"pia::verify::verifyModule\("],
    "lower": [r"pia::codegen::lowerToCore\(", r"pia::codegen::applyLowerings\("],
    "llvm": [r"pia::codegen::lowerToLLVM\(", r"pia::codegen::translate\("],
    "emit": [r"pia::codegen::emitObject\("],
}


def callgrind(cmd, cwd):
    """{function: inclusive instructions} and the total, for one run."""
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, "cg.out")
        p = subprocess.run(["valgrind", "--tool=callgrind",
                            "--callgrind-out-file=" + out] + cmd,
                           cwd=cwd, capture_output=True, text=True)
        if p.returncode:
            return None, None
        ann = subprocess.run(["callgrind_annotate", "--inclusive=yes",
                              "--threshold=100", out],
                             capture_output=True, text=True).stdout
    total, costs = None, {}
    for line in ann.splitlines():
        m = re.match(r"^\s*([\d,]+)\s+\([\s\d.]+%\)\s+(.*)$", line)
        if not m:
            continue
        n = int(m.group(1).replace(",", ""))
        if "PROGRAM TOTALS" in m.group(2):
            total = n
        elif not m.group(2).startswith("=>"):
            costs[m.group(2)] = max(n, costs.get(m.group(2), 0))
    return costs, total


def phase_instructions(costs):
    """Each phase's instructions: for each of its functions, the costliest
    entry that names it (an overload that calls another counts once)."""
    out = {}
    for phase, patterns in PHASES.items():
        n, seen = 0, False
        for pat in patterns:
            found = [c for f, c in costs.items() if re.search(pat, f)]
            seen = seen or bool(found)
            n += max(found) if found else 0
        # A phase none of whose functions callgrind saw (inlined away, as
        # ThinLTO once did to parseProgram, #893) has no count: zero would
        # read as a 100% gain and ratchet the baseline to nothing.
        if not seen:
            print("compiler_bench: no function of phase %r in the profile; "
                  "it is left out" % phase, file=sys.stderr)
            continue
        out[phase] = n
    return out


def measure_one(piac, name, path, cache, count):
    """One input's row, or None when it failed. Each input has its own
    proof cache, so inputs can run side by side."""
    with tempfile.TemporaryDirectory() as tmp:
        stats = os.path.join(tmp, "stats.json")
        cmd = [piac, "--emit=obj"] + PIN + ["-o", os.path.join(tmp, "x.o"), "--jobs=1",
               "--proof-cache=" + os.path.join(cache, name), "--stats=" + stats,
               os.path.basename(path)]
        p = subprocess.run(cmd, cwd=os.path.dirname(path), capture_output=True,
                           text=True)
        if p.returncode or not os.path.exists(stats):
            print("compiler_bench: %s failed (exit %d):\n%s"
                  % (name, p.returncode, p.stderr[-2000:]), file=sys.stderr)
            return None
        data = json.load(open(stats))
        row = {"counts": data["counts"], "phases_ms": data["phases_ms"],
               "total_ms": data["total_ms"], "peak_rss_kib": data["peak_rss_kib"]}
        if count:
            costs, total = callgrind(cmd[:-2] + [os.path.basename(path)],
                                     os.path.dirname(path))
            if costs is None:
                print("compiler_bench: %s failed under callgrind" % name,
                      file=sys.stderr)
                return None
            row["instructions"] = phase_instructions(costs)
            row["instructions"]["total"] = total
    print("%-20s %s" % (name, json.dumps(row.get("instructions", row["counts"]))),
          file=sys.stderr)
    return row


def measure(piac, inputs, cache, count, jobs):
    """Every input's row, `jobs` at a time: callgrind is single-threaded and
    its counts do not depend on what else runs, so the inputs run side by
    side. The wall times do, which is one reason they only trend."""
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = {name: pool.submit(measure_one, piac, name, path, cache, count)
                   for name, path in inputs.items()}
    results = {name: f.result() for name, f in futures.items()}
    failed = any(r is None for r in results.values())
    return {k: v for k, v in results.items() if v is not None}, failed


def host_label():
    try:
        for line in open("/proc/cpuinfo"):
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.machine()


def pct(new, old):
    return (new - old) / old * 100.0 if old else 0.0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--piac", required=True)
    ap.add_argument("--out", help="write this run as JSON")
    ap.add_argument("--summary", help="append a Markdown table here")
    ap.add_argument("--baseline", default=BASELINE)
    ap.add_argument("--write-baseline", action="store_true")
    ap.add_argument("--no-callgrind", action="store_true",
                    help="skip the instruction counts")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1,
                    help="inputs measured at once (default: one per CPU)")
    ap.add_argument("--only", action="append", default=[],
                    help="measure only this input (repeatable)")
    args = ap.parse_args()

    piac = os.path.abspath(args.piac)
    count = not args.no_callgrind and shutil.which("valgrind") is not None
    work = tempfile.mkdtemp(prefix="compiler_bench.")
    try:
        inputs = gen.write(os.path.join(work, "stress"))
        for rel in REAL:
            inputs[os.path.splitext(os.path.basename(rel))[0]] = os.path.join(ROOT, rel)
        if args.only:
            inputs = {k: v for k, v in inputs.items() if k in args.only}
        cache = os.path.join(work, "cache")
        results, failed = measure(piac, inputs, cache, count, args.jobs)
        report = {"host": host_label(), "codegen": " ".join(PIN), "inputs": results,
                  "piac": {"bytes": os.path.getsize(piac)}}
        if count:
            _, total = callgrind([piac, "--version"], work)
            if total:
                report["piac"]["startup_instructions"] = total
    finally:
        shutil.rmtree(work, ignore_errors=True)

    if args.out:
        with open(args.out, "w") as f:
            json.dump(report, f, indent=2, sort_keys=True)
            f.write("\n")
    if args.write_baseline:
        keep = {"host": report["host"], "codegen": report["codegen"], "piac": report["piac"],
                "inputs": {}}
        for name, row in results.items():
            keep["inputs"][name] = {k: row[k] for k in ("counts", "peak_rss_kib", "instructions")
                                    if k in row}
        with open(args.baseline, "w") as f:
            json.dump(keep, f, indent=2, sort_keys=True)
            f.write("\n")
        print("compiler_bench: wrote %s" % args.baseline, file=sys.stderr)
        return 1 if failed else 0

    base = json.load(open(args.baseline)) if os.path.exists(args.baseline) else {"inputs": {}}
    lines = ["### Compiler benchmark (ADR 0099)", "",
             "Instructions per phase under callgrind (proof cache warm, so Z3's "
             "search is not counted), and peak RSS. Against `bench/compiler/baseline.json`.", "",
             "| input | phase | instructions | vs baseline |", "| --- | --- | ---: | ---: |"]
    for name, row in results.items():
        old = base["inputs"].get(name, {}).get("instructions", {})
        for phase, n in row.get("instructions", {}).items():
            vs = "%+.1f%%" % pct(n, old[phase]) if old.get(phase) else "new"
            lines.append("| %s | %s | %d | %s |" % (name, phase, n, vs))
        rss = base["inputs"].get(name, {}).get("peak_rss_kib")
        lines.append("| %s | peak RSS (KiB) | %d | %s |"
                     % (name, row["peak_rss_kib"],
                        "%+.1f%%" % pct(row["peak_rss_kib"], rss) if rss else "new"))
    text = "\n".join(lines) + "\n"
    print(text)
    if args.summary:
        with open(args.summary, "a") as f:
            f.write(text)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
