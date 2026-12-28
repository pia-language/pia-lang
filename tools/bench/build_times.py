#!/usr/bin/env python3
"""Build times: how long Pia's demos and codegen benchmarks take to prove,
compile and link, and how long the other languages take to compile the same
benchmarks (ADR 0032, amendment of 2026-12-01).

Every benchmark comparison Pia publishes against another language gives build
times beside run times, for Pia and for each other compiler, with the flags
and the machine. This script measures them outside Bazel, one step at a time,
so that each number is one command on one stated machine:

* Pia, for each module of a program (its entry files and every module they
  import, found from their `import` lines):
  - interface: `piac --emit=interface`.
  - cold: `piac --emit=obj --bitcode` with an empty proof cache, which proves
    every goal and then compiles. This is a clean build.
  - warm: the same command again with the proof cache the cold run filled, so
    no goal goes to Z3. This is a rebuild after a change elsewhere.
  - front end: `piac --verify --verify-stats` with that cache, less the time
    it reports for encoding the goals (`encode_ms`). Encoding runs whether
    or not a proof is cached, so it is its own column.
  - prove: cold minus warm, the time Z3 spends solving.
  - code generation: warm minus the cached `--verify`.
* link: `piac --link -O3` over the modules' bitcode for a program built as one
  unit (`pia_link`), then the C compiler compiles the C harness and links.
* other languages: each codegen benchmark's C, C++, Rust and Zig programs,
  compiled with bench/codegen/flags.bzl's flags, to an executable.
* micro benchmarks (ADR 0117): each language's cases, built as bench/micro's
  drivers link them, with the same flags: Pia's modules as above, C++ to an
  object, Rust to a static library. The driver, Google Benchmark and its
  link are the same for every language, so they are left out.

Each command runs --runs times and the median is kept. Modules are built one
at a time, each proved with --jobs solver threads; `serial` is the sum, the
time on one core's worth of build parallelism. Bazel starts a module as soon
as the interfaces it imports exist, so with enough cores a clean build takes
about as long as its costliest module, given as `longest`.

    B=$(tools/cloud/fetch-piac.sh)
    python3 tools/bench/build_times.py --piac $B/piac \\
        --out build-times.json --summary build-times.md

Exit status: 0 when every step succeeded, 1 when one failed.
"""
import argparse
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CONFIG = os.path.join(ROOT, "tools", "bench", "build_times.json")

# bench/codegen/flags.bzl, for the host's platform.
LINUX = sys.platform.startswith("linux")
C_OPTS = ["-O3", "-ffp-contract=off", "-fno-stack-protector",
          "-fomit-frame-pointer"] + (["-march=x86-64-v3"] if LINUX else ["-mcpu=apple-m1"])
RUST_OPTS = ["-Copt-level=3", "-Cdebuginfo=0",
             "-Ctarget-cpu=" + ("x86-64-v3" if LINUX else "apple-m1")]
ZIG_OPTS = ["-OReleaseFast", "-mcpu=" + ("x86_64_v3" if LINUX else "apple_m1")]
PIAC_TARGET = (["--target=x86_64-unknown-linux-gnu", "--cpu=x86-64-v3"] if LINUX
               else ["--target=arm64-apple-macosx14.0.0", "--cpu=apple-m1"])
# tools/piac/pia.bzl's defaults.
PIAC_LIMITS = ["--solver-rlimit=1200000000", "--solver-timeout=600000"]
# The demos' C, as `bazel build -c opt` compiles it.
DEMO_C_OPTS = ["-O2", "-DNDEBUG"]

IMPORT = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.M)


def timed(cmd, cwd=None, env=None):
    """Runs cmd and returns its wall time in seconds, or raises on failure."""
    start = time.perf_counter()
    proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, check=False)
    elapsed = time.perf_counter() - start
    if proc.returncode != 0:
        raise RuntimeError("%s failed (%d):\n%s" % (" ".join(cmd), proc.returncode,
                                                     proc.stdout[-3000:]))
    return elapsed


def median_of(runs, step):
    return statistics.median(step() for _ in range(runs))


def module_file(name, config):
    """The source file of an imported module: Pia.Float.Exp.Exp is the
    interface Exp of lib/Pia/Float/Exp.pia."""
    path = name.split(".")[:-1]
    # A module generated per target, such as Pia.Sys.Posix, whose source
    # the pia_library rule selects by platform.
    per_target = config.get("target_modules", {}).get(".".join(path))
    if per_target:
        return per_target["linux" if LINUX else "macos"]
    if path and path[0] in config.get("modules", {}):
        return config["modules"][path[0]]
    candidate = os.path.join("lib", *path) + ".pia"
    if os.path.exists(os.path.join(ROOT, candidate)):
        return candidate
    return None


def closure(entries, config):
    """Every module the entries need, imports first, and each one's imports."""
    order, deps = [], {}

    def visit(path, stack):
        if path in deps:
            return
        if path in stack:
            raise RuntimeError("import cycle through " + path)
        with open(os.path.join(ROOT, path), encoding="utf-8") as f:
            text = f.read()
        mine = []
        for name in IMPORT.findall(text):
            dep = module_file(name, config)
            if dep is None:
                if name.startswith("Mathlib") or name == "Statements":
                    continue  # a Lean import in a literate page
                raise RuntimeError("%s imports %s, which has no file" % (path, name))
            if dep != path and dep not in mine:
                mine.append(dep)
        for dep in mine:
            visit(dep, stack + [path])
        deps[path] = mine
        order.append(path)

    for entry in entries:
        visit(entry, [])
    return order, deps


def lean_receipts(path, args, config):
    """The Lean receipts a module's `by lean` lemmas are checked against
    (pia_lean_proof, ADR 0061). Only Bazel builds them, so they are passed in
    with --lean-receipts; the Lean build's own time is not counted."""
    name = config.get("lean_receipts", {}).get(path)
    if not name:
        return []
    receipt = os.path.join(args.lean_receipts or "", name + ".receipt")
    if not args.lean_receipts or not os.path.exists(receipt):
        raise RuntimeError("%s needs %s; build it with bazel and pass its directory "
                           "with --lean-receipts" % (path, name + ".receipt"))
    return ["--lean-receipt=" + receipt]


def below(path, deps):
    """Every module path imports, directly or through others, imports first."""
    seen = []

    def visit(p):
        for d in deps[p]:
            if d not in seen:
                visit(d)
                seen.append(d)

    visit(path)
    return seen


def build_pia(args, config, modules, deps, work, tag):
    """Builds each module cold and warm; returns per-module timings."""
    rows = {}
    iface = {}
    for path in modules:
        key = re.sub(r"[^A-Za-z0-9]", "_", path)
        iface[path] = os.path.join(work, key + ".piai")
        src = os.path.join(ROOT, path)
        # Every interface below the module, not only its own imports: an
        # imported interface can name another module's types (Map's names
        # Pia.Theory.Assoc's), as pia_library passes them transitively.
        iface_args = ["--iface-path=" + iface[d] for d in below(path, deps)]
        allow = lean_receipts(path, args, config)
        obj = os.path.join(work, key + ".o")
        bc = os.path.join(work, key + ".bc")
        base = ([args.piac, "--emit=obj", "-o", obj, "--bitcode=" + bc] + PIAC_TARGET +
                iface_args + allow + PIAC_LIMITS + ["--jobs=%d" % args.jobs, src])

        def interface():
            shutil.rmtree(iface[path], ignore_errors=True)
            os.makedirs(iface[path])
            # With its imports' interfaces, as Bazel writes it: the marks an
            # interface carries (ADR 0098, #684) depend on them, and so does
            # the hash an importer's object links against.
            return timed([args.piac, "--emit=interface", "-o", iface[path]] +
                         iface_args + [src])

        def cold():
            cache = tempfile.mkdtemp(dir=work)
            try:
                return timed(base + ["--proof-cache=" + cache])
            finally:
                shutil.rmtree(cache, ignore_errors=True)

        warm_cache = os.path.join(work, key + ".cache")

        def warm():
            return timed(base + ["--proof-cache=" + warm_cache])

        row = {"interface_s": median_of(args.runs, interface)}
        row["cold_s"] = median_of(args.runs, cold)
        timed(base + ["--proof-cache=" + warm_cache])  # fills the cache
        row["warm_s"] = median_of(args.runs, warm)
        goal_keys = os.path.join(warm_cache, "goals")

        # A rebuild that encodes every goal, for the split below: proving is
        # what a clean build adds to it, and code generation what it adds to
        # --verify.
        def encoding():
            shutil.rmtree(goal_keys, ignore_errors=True)
            return timed(base + ["--proof-cache=" + warm_cache])

        encoding_s = median_of(args.runs, encoding)
        verify = ([args.piac, "--verify", "--verify-stats"] + iface_args + allow +
                  PIAC_LIMITS + ["--jobs=%d" % args.jobs, "--proof-cache=" + warm_cache, src])
        # Encoding every goal, with every proof cached: without the keys that
        # find a goal before it is encoded (<cache>/goals), piac encodes each
        # to look it up. --verify-stats says how long it took.
        encodes = []

        def front_end():
            shutil.rmtree(goal_keys, ignore_errors=True)
            start = time.perf_counter()
            out = subprocess.run(verify, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, check=False).stdout
            elapsed = time.perf_counter() - start
            match = re.search(r"encode_ms=(\d+)", out)
            encodes.append(int(match.group(1)) / 1000.0 if match else 0.0)
            return elapsed
        row["front_end_s"] = median_of(args.runs, front_end)
        row["encode_s"] = statistics.median(encodes)
        row["prove_s"] = max(0.0, row["cold_s"] - encoding_s)
        row["codegen_s"] = max(0.0, encoding_s - row["front_end_s"])
        row["object"], row["bitcode"] = obj, bc
        rows[path] = row
        print("%s %s: interface %.2f s, cold %.2f s, warm %.2f s" %
              (tag, path, row["interface_s"], row["cold_s"], row["warm_s"]),
              file=sys.stderr)
    return rows


def totals(rows):
    serial = sum(r["interface_s"] + r["cold_s"] for r in rows.values())
    return {
        "modules": len(rows),
        "serial_cold_s": serial,
        "serial_warm_s": sum(r["interface_s"] + r["warm_s"] for r in rows.values()),
        "front_end_s": sum(r["interface_s"] + r["front_end_s"] - r["encode_s"]
                           for r in rows.values()),
        "encode_s": sum(r["encode_s"] for r in rows.values()),
        "prove_s": sum(r["prove_s"] for r in rows.values()),
        "codegen_s": sum(r["codegen_s"] for r in rows.values()),
        "longest_s": max((r["cold_s"] for r in rows.values()), default=0.0),
        "longest_module": max(rows, key=lambda p: rows[p]["cold_s"]) if rows else None,
    }


def link_demo(args, demo, rows, work):
    """The demo's link: piac --link for one optimised unit, then the C."""
    out = {}
    objects = [r["object"] for r in rows.values()]
    if demo["link"] == "lto":
        linked = os.path.join(work, "linked.o")
        bitcode = [r["bitcode"] for r in rows.values()]
        out["piac_link_s"] = median_of(args.runs, lambda: timed(
            [args.piac, "--link", "-o", linked, "-O3"] + PIAC_TARGET + bitcode))
        objects = [linked]
    no_link = demo.get("no_link") or demo.get("no_link_" + sys.platform)
    if demo.get("c") and demo["link"] != "none" and not no_link:
        exe = os.path.join(work, "program")
        cmd = ([args.cc] + DEMO_C_OPTS + ["-I" + ROOT, "-o", exe] +
               [os.path.join(ROOT, c) for c in demo["c"]] + objects + ["-lm"])
        out["c_compile_link_s"] = median_of(args.runs, lambda: timed(cmd))
        out["c_flags"] = " ".join(DEMO_C_OPTS)
    elif demo.get("c") and demo["link"] != "none":
        # The C is still compiled, without the final link.
        cmd = ([args.cc] + DEMO_C_OPTS + ["-I" + ROOT, "-c"] +
               [os.path.join(ROOT, c) for c in demo["c"]])
        out["c_compile_link_s"] = median_of(args.runs, lambda: timed(cmd, cwd=work))
        out["c_flags"] = " ".join(DEMO_C_OPTS + ["-c"])
        out["not_linked"] = no_link
    for other in demo.get("compare", []):
        # The program Pia's is compared with, fetched at a pinned commit and
        # compiled as the comparison compiles it.
        src = os.path.join(work, os.path.basename(other["url"]))
        subprocess.run(["curl", "-sSfL", "--retry", "3", "-o", src, other["url"]], check=True)
        cmd = [args.cc if c == "{cc}" else c.replace("{src}", src).replace(
            "{out}", os.path.join(work, "compare")) for c in other["compile"]]
        out.setdefault("compare", {})[other["name"]] = {
            "cold_s": median_of(args.runs, lambda: timed(cmd)),
            "flags": " ".join(os.path.basename(args.cc) if c == "{cc}" else
                              c.replace("{out}", "a.out").replace(
                                  "{src}", os.path.basename(other["url"]))
                              for c in other["compile"]),
        }
    return out


def patched(path, work):
    """The reference with its third_party patch applied, as the genrules do."""
    src = os.path.join(ROOT, path)
    patch = src + ".patch"
    if not os.path.exists(patch):
        return src
    dest = os.path.join(work, os.path.basename(path))
    shutil.copy(src, dest)
    subprocess.run(["patch", "--quiet", dest, patch], check=True)
    return dest


def build_codegen(args, name, problem, config, work):
    entry = {"programs": {}}
    modules, deps = closure([problem["pia"]], config)
    rows = build_pia(args, config, modules, deps, work, name)
    t = totals(rows)
    exe = os.path.join(work, name + "_pia")
    driver = os.path.join(ROOT, problem["driver"])
    objects = [r["object"] for r in rows.values()]
    link_s = median_of(args.runs, lambda: timed(
        [args.cc] + C_OPTS + ["-o", exe, driver] + objects + ["-lm"]))
    entry["programs"]["pia"] = {
        "prove_s": t["prove_s"],
        "front_end_s": t["front_end_s"],
        "encode_s": t["encode_s"],
        "codegen_s": t["codegen_s"],
        "link_s": link_s,
        "cold_s": t["serial_cold_s"] + link_s,
        "warm_s": t["serial_warm_s"] + link_s,
        "flags": "piac -O3 %s; driver: %s %s" % (" ".join(PIAC_TARGET), args.cc,
                                                 " ".join(C_OPTS)),
    }
    cc = {"c": (args.cc, []), "control": (args.cc, []),
          "cpp": (args.cxx, ["-std=c++20"])}
    for lang in ("control", "c", "cpp"):
        if lang not in problem:
            continue
        compiler, extra = cc[lang]
        src = patched(problem[lang], work)
        cmd = [compiler] + C_OPTS + extra + ["-o", os.path.join(work, name + "_" + lang),
                                             src, "-lm"]
        entry["programs"][lang] = {"cold_s": median_of(args.runs, lambda: timed(cmd)),
                                   "flags": " ".join([os.path.basename(compiler)] + C_OPTS + extra)}
    if "rust" in problem and args.rustc:
        src = patched(problem["rust"], work)
        cmd = [args.rustc, "--edition=2021"] + RUST_OPTS + [
            "-o", os.path.join(work, name + "_rust"), src]
        entry["programs"]["rust"] = {"cold_s": median_of(args.runs, lambda: timed(cmd)),
                                     "flags": " ".join(["rustc", "--edition=2021"] + RUST_OPTS)}
    if "zig" in problem and args.zig:
        src = patched(problem["zig"], work)
        extra = ["-lc"] if problem.get("zig_libc") else []
        cache = os.path.join(work, "zig-cache")
        local = os.path.join(work, "zig-local")

        def zig(clean):
            # Zig caches every compilation. A clean build starts from empty
            # caches, so it also builds compiler_rt and, with -lc, libc's
            # startup files; a rebuild keeps those in the global cache and
            # compiles only the program again.
            if clean:
                shutil.rmtree(cache, ignore_errors=True)
            shutil.rmtree(local, ignore_errors=True)
            return timed([args.zig, "build-exe"] + ZIG_OPTS + extra + [
                "--cache-dir", local, "--global-cache-dir", cache,
                "-femit-bin=" + os.path.join(work, name + "_zig"), src])
        row = {"cold_s": median_of(args.runs, lambda: zig(True))}
        row["warm_s"] = median_of(args.runs, lambda: zig(False))
        row["flags"] = " ".join(["zig build-exe"] + ZIG_OPTS + extra)
        entry["programs"]["zig"] = row
    if args.run_times and name in args.problems:
        # The run time beside the build time, on the same machine: the median
        # of --run-times runs on the benchmark's input after one warm-up, as
        # tools/bench/codegen_bench.py times them, once each program prints
        # the problem's answer.
        spec = args.problems[name]
        for program, row in entry["programs"].items():
            exe = os.path.join(work, name + "_" + program)
            proc = subprocess.run([exe] + spec["count_args"], stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, check=False)
            if proc.returncode != 0 or proc.stdout.strip() != spec["count_expected"]:
                raise RuntimeError("%s %s printed %r" % (name, program, proc.stdout))
            subprocess.run([exe] + spec["args"], stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL, check=False)
            times = []
            for _ in range(args.run_times):
                start = time.perf_counter()
                subprocess.run([exe] + spec["args"], stdout=subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL, check=False)
                times.append(time.perf_counter() - start)
            row["run_s"] = statistics.median(times)
    for program, row in entry["programs"].items():
        print("%s %s: %s" % (name, program, row), file=sys.stderr)
    return entry


def with_cache(args, cmd, variable, main, work):
    """Times cmd with an empty cache, which the environment variable names, and
    again after a change of the file main, of which it builds a copy for Go."""
    cache = os.path.join(work, "cache")
    copy = os.path.join(work, "main" + os.path.splitext(main)[1])
    if main in cmd:
        shutil.copyfile(main, copy)
        cmd = [copy if c == main else c for c in cmd]
    else:
        copy = main

    def clean():
        shutil.rmtree(cache, ignore_errors=True)
        return timed(cmd, env={**os.environ, variable: cache})

    def again():
        with open(copy, "a", encoding="utf-8") as f:
            f.write("\n// changed\n")
        return timed(cmd, env={**os.environ, variable: cache})

    row = {"cold_s": median_of(args.runs, clean), "warm_s": median_of(args.runs, again)}
    shutil.rmtree(cache, ignore_errors=True)
    return row


def build_micro(args, name, bench, config, work):
    """The build times of one micro benchmark's cases (ADR 0117, section 5)."""
    entry = {"programs": {}}
    modules, deps = closure([bench["pia"]], config)
    rows = build_pia(args, config, modules, deps, work, name)
    t = totals(rows)
    entry["programs"]["pia"] = {
        "prove_s": t["prove_s"],
        "front_end_s": t["front_end_s"],
        "encode_s": t["encode_s"],
        "codegen_s": t["codegen_s"],
        "cold_s": t["serial_cold_s"],
        "warm_s": t["serial_warm_s"],
        "flags": "piac -O3 %s" % " ".join(PIAC_TARGET),
    }
    if "cpp" in bench:
        extra = ["-std=c++20", "-c"]
        cmd = [args.cxx] + C_OPTS + extra + ["-o", os.path.join(work, name + "_cpp.o"),
                                             os.path.join(ROOT, bench["cpp"])]
        entry["programs"]["cpp"] = {"cold_s": median_of(args.runs, lambda: timed(cmd)),
                                    "flags": " ".join([os.path.basename(args.cxx)] + C_OPTS + extra)}
    for lang, variant in bench.get("cpp_variants", {}).items():
        # Another C++ library's container: its source, the defines that pick
        # it, and its headers' directories, where `@repo/dir` is a directory
        # of a Bazel external repository (`bazel build` the benchmark
        # first), and `headers` maps an include path to a file of this
        # repository, for a header Bazel would place there.
        extra = ["-std=c++20", "-c"] + ["-D" + d for d in variant.get("defines", [])]
        includes = []
        for inc in variant.get("includes", []):
            if inc.startswith("@"):
                includes.append(os.path.join(external_dir(args), inc[1:]))
            else:
                includes.append(os.path.join(ROOT, inc))
        if variant.get("headers"):
            hdrs = os.path.join(work, "include_" + lang)
            for dest, src in variant["headers"].items():
                os.makedirs(os.path.dirname(os.path.join(hdrs, dest)), exist_ok=True)
                shutil.copyfile(os.path.join(ROOT, src), os.path.join(hdrs, dest))
            includes.append(hdrs)
        cmd = [args.cxx] + C_OPTS + extra + ["-I" + i for i in includes] + [
            "-o", os.path.join(work, name + "_" + lang + ".o"), os.path.join(ROOT, variant["src"])]
        entry["programs"][lang] = {"cold_s": median_of(args.runs, lambda: timed(cmd)),
                                   "flags": " ".join([os.path.basename(args.cxx)] + C_OPTS + extra)}
    if "rust" in bench and args.rustc:
        extra = ["--edition=2021", "--crate-type=staticlib"]
        cmd = [args.rustc] + extra + RUST_OPTS + [
            "-o", os.path.join(work, "lib" + name + "_rust.a"), os.path.join(ROOT, bench["rust"])]
        entry["programs"]["rust"] = {"cold_s": median_of(args.runs, lambda: timed(cmd)),
                                     "flags": " ".join(["rustc"] + extra + RUST_OPTS)}
    # Whole programs built by their language's own tool. A clean build starts
    # with no cache, so it compiles what the program uses of the standard
    # library or of its crates too, as the Pia row proves the library's
    # modules; a rebuild follows a change of the program's own file.
    for lang, src in bench.get("go", {}).items():
        if args.go:
            cmd = [args.go, "build", "-o", os.path.join(work, lang), os.path.join(ROOT, src)]
            entry["programs"][lang] = with_cache(args, cmd, "GOCACHE", os.path.join(ROOT, src), work)
            entry["programs"][lang]["flags"] = "go build"
    for lang, crate in bench.get("cargo", {}).items():
        if args.cargo:
            copy = os.path.join(work, lang)
            shutil.copytree(os.path.join(ROOT, crate), copy, ignore=shutil.ignore_patterns("target"))
            cmd = [args.cargo, "build", "--release", "--locked", "--manifest-path",
                   os.path.join(copy, "Cargo.toml")]
            timed([args.cargo, "fetch", "--locked", "--manifest-path", cmd[-1]])
            entry["programs"][lang] = with_cache(args, cmd, "CARGO_TARGET_DIR",
                                                 os.path.join(copy, "src", "main.rs"), work)
            entry["programs"][lang]["flags"] = "cargo build --release"
    for program, row in entry["programs"].items():
        print("%s %s: %s" % (name, program, row), file=sys.stderr)
    return entry


def external_dir(args):
    """Bazel's directory of external repositories, for a micro benchmark's
    C++ libraries: --external, or `bazel info output_base`'s."""
    if not args.external:
        proc = subprocess.run(["bazel", "info", "output_base"], cwd=ROOT,
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              text=True, check=True)
        args.external = os.path.join(proc.stdout.strip(), "external")
    return args.external


def version(cmd):
    try:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, check=False)
        return proc.stdout.strip().splitlines()[0]
    except (OSError, IndexError):
        return None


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


def fmt(seconds):
    return "" if seconds is None else "%.2f" % seconds


def summary(report):
    lines = ["## Build times", "",
             "Host: %s, %d cores; %s; %s." % (report["host"], report["cores"],
                                              report["tools"]["piac"], report["tools"]["cc"]),
             "Medians of %d runs, in seconds. Each Pia module is proved with "
             "--jobs=%d, one module at a time." % (report["runs"], report["jobs"]), ""]
    if report.get("demos"):
        lines += ["| Demo | Modules | Clean build | Front end | Encoding | Proving | Code generation | "
                  "Link | Rebuild, proofs cached | Costliest module |",
                  "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |"]
        for name, d in report["demos"].items():
            t, l = d["totals"], d["link"]
            link = l.get("piac_link_s", 0.0) + l.get("c_compile_link_s", 0.0)
            lines.append("| %s | %d | %s | %s | %s | %s | %s | %s | %s | %s (%s) |" % (
                name, t["modules"], fmt(t["serial_cold_s"] + link), fmt(t["front_end_s"]),
                fmt(t["encode_s"]), fmt(t["prove_s"]), fmt(t["codegen_s"]), fmt(link) if link else "",
                fmt(t["serial_warm_s"] + link), t["longest_module"], fmt(t["longest_s"])))
        lines.append("")
        for name, d in report["demos"].items():
            for other, row in d["link"].get("compare", {}).items():
                lines.append("Compared with %s: `%s` builds in %s s." % (
                    other, row["flags"], fmt(row["cold_s"])))
        lines.append("")
    if report.get("codegen"):
        lines += ["| Problem | Program | Clean build | Front end | Encoding | Proving "
                  "| Code generation | Link | Rebuild | Run | Flags |",
                  "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |"]
        for name, e in report["codegen"].items():
            for program, row in e["programs"].items():
                lines.append("| %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | `%s` |" % (
                    name, program, fmt(row["cold_s"]), fmt(row.get("front_end_s")),
                    fmt(row.get("encode_s")),
                    fmt(row.get("prove_s")), fmt(row.get("codegen_s")), fmt(row.get("link_s")),
                    fmt(row.get("warm_s", row["cold_s"])), fmt(row.get("run_s")), row["flags"]))
        lines.append("")
    if report.get("micro"):
        lines += ["| Micro benchmark | Cases | Clean build | Front end | Encoding | Proving "
                  "| Code generation | Rebuild | Flags |",
                  "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |"]
        for name, e in report["micro"].items():
            for program, row in e["programs"].items():
                lines.append("| %s | %s | %s | %s | %s | %s | %s | %s | `%s` |" % (
                    name, program, fmt(row["cold_s"]), fmt(row.get("front_end_s")),
                    fmt(row.get("encode_s")), fmt(row.get("prove_s")),
                    fmt(row.get("codegen_s")), fmt(row.get("warm_s", row["cold_s"])),
                    row["flags"]))
        lines.append("")
    return "\n".join(lines)


def save(args, report):
    """Writes the report so far, so that a long run that is stopped keeps
    what it measured."""
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)
            f.write("\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--piac", required=True)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++"))
    parser.add_argument("--rustc", default=shutil.which("rustc"))
    parser.add_argument("--external",
                        help="Bazel's external repositories, for the micro benchmarks' "
                             "C++ libraries (default: under `bazel info output_base`)")
    parser.add_argument("--zig", default=shutil.which("zig"))
    parser.add_argument("--go", default=shutil.which("go"))
    parser.add_argument("--cargo", default=shutil.which("cargo"))
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--only", action="append", default=[],
                        help="build only this demo or problem (repeatable)")
    parser.add_argument("--no-demos", action="store_true")
    parser.add_argument("--no-codegen", action="store_true")
    parser.add_argument("--no-micro", action="store_true")
    parser.add_argument("--lean-receipts",
                        help="a directory holding the .receipt files of tools/bench/"
                        "build_times.json's lean_receipts, from bazel build")
    parser.add_argument("--run-times", type=int, default=0,
                        help="also time each codegen program's run this many times")
    parser.add_argument("--out", help="write the JSON report here")
    parser.add_argument("--summary", help="write a Markdown summary here")
    args = parser.parse_args()
    args.piac = os.path.abspath(args.piac)

    with open(CONFIG, encoding="utf-8") as f:
        config = json.load(f)
    with open(os.path.join(ROOT, "bench", "codegen", "problems.json"), encoding="utf-8") as f:
        args.problems = json.load(f)
    report = {
        "host": host_label(), "cores": os.cpu_count(), "runs": args.runs,
        "jobs": args.jobs,
        "tools": {"piac": version([args.piac, "--version"]),
                  "cc": version([args.cc, "--version"]),
                  "cxx": version([args.cxx, "--version"]),
                  "rustc": version([args.rustc, "--version"]) if args.rustc else None,
                  "zig": ("zig " + version([args.zig, "version"])) if args.zig else None,
                  "go": version([args.go, "version"]) if args.go else None,
                  "cargo": version([args.cargo, "--version"]) if args.cargo else None},
        "demos": {}, "codegen": {}, "micro": {},
    }
    failed = False
    with tempfile.TemporaryDirectory() as tmp:
        if not args.no_demos:
            for name, demo in config["demos"].items():
                if args.only and name not in args.only:
                    continue
                work = os.path.join(tmp, name)
                os.makedirs(work)
                try:
                    modules, deps = closure(demo["pia"], config)
                    rows = build_pia(args, config, modules, deps, work, name)
                    report["demos"][name] = {
                        "page": demo.get("page"),
                        "modules": {p: {k: v for k, v in r.items()
                                        if k not in ("object", "bitcode")}
                                    for p, r in rows.items()},
                        "totals": totals(rows),
                        "link": link_demo(args, demo, rows, work),
                    }
                except RuntimeError as e:
                    print("%s: %s" % (name, e), file=sys.stderr)
                    failed = True
                save(args, report)
        if not args.no_codegen:
            for name, problem in config["codegen"].items():
                if args.only and name not in args.only:
                    continue
                work = os.path.join(tmp, name)
                os.makedirs(work)
                try:
                    report["codegen"][name] = build_codegen(args, name, problem, config, work)
                except RuntimeError as e:
                    print("%s: %s" % (name, e), file=sys.stderr)
                    failed = True
                save(args, report)
        if not args.no_micro:
            for name, bench in config.get("micro", {}).items():
                if args.only and name not in args.only:
                    continue
                work = os.path.join(tmp, "micro_" + name)
                os.makedirs(work)
                try:
                    report["micro"][name] = build_micro(args, name, bench, config, work)
                except RuntimeError as e:
                    print("%s: %s" % (name, e), file=sys.stderr)
                    failed = True
                save(args, report)

    save(args, report)
    text = summary(report)
    if args.summary:
        with open(args.summary, "w", encoding="utf-8") as f:
            f.write(text)
    print(text)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
