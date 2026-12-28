#!/usr/bin/env python3
"""A ping-pong server on Pia's workers against Go and Tokio (#989).

Runs each case of load.c against each server in turn, so that a slow minute of
the machine falls on all of them, and prints a Markdown table of the medians.
The servers have the first half of the CPUs and the load the rest. README.md
says how to build them.

    python3 bench/pingpong/run.py --bin <folder> [--runs 5] [--out runs.json]
"""
import argparse
import json
import os
import socket
import statistics
import subprocess
import threading
import time

# connections, requests on each, rounds of connections
CASES = [
    ("64 connections kept open", 64, 4000, 1),
    ("1,000 connections kept open", 1000, 250, 1),
    ("a connection for each request, 64 at a time", 64, 1, 400),
]
SERVERS = ["pia", "tokio", "gonet", "gohttp"]


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def listening(port):
    want = f"0100007F:{port:04X}"
    with open("/proc/net/tcp") as f:
        return any(l.split()[1] == want and l.split()[3] == "0A"
                   for l in f.readlines()[1:])


def watch(pid, high):
    """Keeps in high[0] the most KiB that `pid` ever had resident. The peak
    that wait4 gives counts this script's own, from before the exec."""
    try:
        while True:
            with open(f"/proc/{pid}/status") as f:
                high[0] = next(int(l.split()[1]) for l in f
                               if l.startswith("VmHWM"))
            time.sleep(0.005)
    except (OSError, StopIteration):  # It has ended.
        pass


def once(folder, server, conns, requests, rounds, cpus):
    port, half = free_port(), len(cpus) // 2
    pid = os.fork()
    if pid == 0:
        os.sched_setaffinity(0, cpus[:half])
        path = os.path.join(folder, server)
        os.execv(path, [path, str(half), str(port), str(conns * rounds)])
    while not listening(port):
        if os.waitpid(pid, os.WNOHANG)[0]:
            raise SystemExit(f"{server} did not start")
        time.sleep(0.01)
    high = [0]
    watcher = threading.Thread(target=watch, args=(pid, high))
    watcher.start()
    try:
        r = subprocess.run(
            [os.path.join(folder, "load"), str(port), str(half), str(conns),
             str(requests), str(rounds)],
            text=True, stdout=subprocess.PIPE, check=True, timeout=60,
            preexec_fn=lambda: os.sched_setaffinity(0, cpus[half:]))
    except subprocess.SubprocessError:
        os.kill(pid, 9)
        os.wait4(pid, 0)
        raise SystemExit(f"{server} failed under load") from None
    _, status, used = os.wait4(pid, 0)
    watcher.join()
    if status:
        raise SystemExit(f"{server} ended with status {status}")
    _, rate, p50, p99, p999 = map(float, r.stdout.split())
    asked = conns * requests * rounds
    return {"rate": rate, "p50": p50, "p99": p99, "p999": p999,
            "cpu_us": (used.ru_utime + used.ru_stime) * 1e6 / asked,
            "mib": high[0] / 1024}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--bin", required=True)
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("--servers", default=",".join(SERVERS))
    ap.add_argument("--only", default="", help="cases whose title holds this")
    ap.add_argument("--out", help="write every run as JSON here")
    args = ap.parse_args()
    cpus, runs = sorted(os.sched_getaffinity(0)), {}
    print("| Case | Server | Requests/s | p50 us | p99 us | p99.9 us "
          "| CPU us/request | MiB |")
    print("| --- | --- |" + " ---: |" * 6)
    for title, *case in CASES:
        if args.only not in title:
            continue
        got = {s: [] for s in args.servers.split(",")}
        # The first round warms the machine up and is not counted: after a rest
        # every server is two to four times slower.
        for i in range(args.runs + 1):
            for s in got:
                r = once(args.bin, s, *case, cpus)
                if i > 0:
                    got[s].append(r)
        for s, rs in got.items():
            m = {k: statistics.median(r[k] for r in rs) for k in rs[0]}
            print(f"| {title} | {s} | {m['rate']:,.0f} | {m['p50']:.0f} "
                  f"| {m['p99']:.0f} | {m['p999']:.0f} | {m['cpu_us']:.1f} "
                  f"| {m['mib']:.1f} |", flush=True)
        runs[title] = got
    if args.out:
        with open(args.out, "w") as f:
            json.dump(runs, f, indent=1)


if __name__ == "__main__":
    main()
