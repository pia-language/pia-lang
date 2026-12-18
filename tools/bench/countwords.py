#!/usr/bin/env python3
"""Times the count-words programs (bench/countwords, #1141) on Ben Hoyt's
input: the King James Bible ten times over, 43 MB, as countwords' own
benchmark reads it.

Each program reads the text on stdin and writes its counts to /dev/null.
The script checks first that every program prints the same counts (sorted,
since words of equal count come in any order), then runs each --runs times
and gives the median and fastest wall time and the peak resident memory.

    bazel build --config=cloud -c opt --remote_download_outputs=toplevel \\
        //bench/countwords:all
    python3 tools/bench/countwords.py --bin bazel-bin/bench/countwords

The input is fetched once from countwords' repository at the commit
third_party/benchmarks/benhoyt is vendored from, into --input's directory.
"""

import argparse
import os
import statistics
import subprocess
import sys
import tempfile
import time
import urllib.request

COMMIT = "d8c5cf3af2f58f4ca8b4f6d59cfd3329f815c453"
KJV = "https://raw.githubusercontent.com/benhoyt/countwords/%s/kjvbible.txt" % COMMIT
PROGRAMS = ["pia", "c", "cpp", "rust", "c_simple", "cpp_simple", "rust_simple"]


def ensure_input(path):
    """The King James Bible ten times over, at path, fetched if missing."""
    if os.path.exists(path):
        return
    with urllib.request.urlopen(KJV) as r:
        one = r.read()
    with open(path, "wb") as f:
        for _ in range(10):
            f.write(one)


def run(exe, path, out):
    """Wall seconds of one run of exe on path."""
    with open(path, "rb") as f:
        start = time.perf_counter()
        subprocess.run([exe], stdin=f, stdout=out, check=True)
        return time.perf_counter() - start


# A launcher small enough that its own memory, which a child's peak counts
# until exec replaces it, does not hide the program's: forks, runs argv[1]
# and prints the peak resident KiB wait4 reports for it.
PEAK_C = r"""
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
int main(int argc, char **argv) {
  pid_t pid = fork();
  if (pid == 0) { execv(argv[1], argv + 1); _exit(127); }
  int status; struct rusage u;
  if (wait4(pid, &status, 0, &u) < 0 || !WIFEXITED(status) || WEXITSTATUS(status))
    return 1;
  printf("%ld\n", u.ru_maxrss);
  return 0;
}
"""


def launcher(cc, work):
    """Builds the peak-memory launcher into work."""
    src = os.path.join(work, "peak.c")
    exe = os.path.join(work, "peak")
    with open(src, "w") as f:
        f.write(PEAK_C)
    subprocess.run([cc, "-O2", "-o", exe, src], check=True)
    return exe


def peak_kib(peak, exe, path):
    """Peak resident KiB of one run of exe on path."""
    with open(path, "rb") as f:
        out = subprocess.run([peak, exe], stdin=f, capture_output=True, check=True)
    return int(out.stdout.splitlines()[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--bin", required=True,
                        help="the directory holding countwords_<program>")
    parser.add_argument("--input", default="/tmp/kjvbible_x10.txt")
    parser.add_argument("--runs", type=int, default=7)
    parser.add_argument("--programs", nargs="*", default=PROGRAMS)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    ensure_input(args.input)
    work = tempfile.mkdtemp()
    peak = launcher(args.cc, work)

    expected, first = None, None
    for name in args.programs:
        exe = os.path.join(args.bin, "countwords_" + name)
        with open(args.input, "rb") as f:
            out = subprocess.run([exe], stdin=f, capture_output=True, check=True).stdout
        counts = sorted(out.splitlines())
        if expected is None:
            expected, first = counts, name
        elif counts != expected:
            sys.exit("%s prints other counts than %s" % (name, first))

    print("| Program | Median (s) | Fastest (s) | Peak memory (MiB) |")
    print("| --- | ---: | ---: | ---: |")
    for name in args.programs:
        exe = os.path.join(args.bin, "countwords_" + name)
        times = []
        with open(os.devnull, "wb") as null:
            run(exe, args.input, null)  # warm-up
            for _ in range(args.runs):
                times.append(run(exe, args.input, null))
        print("| %s | %.3f | %.3f | %.1f |" % (
            name, statistics.median(times), min(times),
            peak_kib(peak, exe, args.input) / 1024))


if __name__ == "__main__":
    main()
