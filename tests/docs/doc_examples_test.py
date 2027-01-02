"""Checks every Pia example in the public documentation against piac.

Usage: doc_examples_test.py <piac> [--pia <pia>] [--library <folder>]
                            <markdown file>...

Each ```ocaml block in a checked Markdown file is a complete Pia program.
By default it must verify: `piac --verify` exits 0, so every goal in it is
proved. Comments just before a block change that:

    <!-- example: name.pia -->   the file name to write it to (default:
                                 example<N>.pia), used by commands below
    <!-- expect: fail -->        `piac --verify` must exit 1 (a goal fails)
    <!-- untested: reason -->    not checked, such as syntax that is
                                 designed but not implemented yet, or
                                 proved by another target; a `source`
                                 is still compared
    <!-- source: path/f.pia -->  the block must be the whole of that file
                                 in the repository, so a page that shows a
                                 program cannot drift from it
    <!-- repl: name.pia -->      a REPL session, written to that file but
                                 not checked with piac --verify
    <!-- flags: --iface-path=. --> more arguments for its piac --verify,
                                 such as where its imports are
    <!-- continues: page -->     the example is the literate page's ```pia
                                 blocks so far followed by this block, so
                                 it can use their imports and definitions
                                 without repeating them

An example that a later ```console block proves with the same flags,
`$ piac --verify <flags> name.pia`, is not proved again on its own: that
command's run is the check, and its exit code must still be the one the
block expects. A failing example's counterexample search is the slowest
step of a page (#1491), and it ran twice.

A command or `flags` may say `$(piac --library-dir)`, as a reader's shell
would: it stands for the folder --library names, which holds the library's
interfaces, or for what piac answers when there is no --library.

A ```console block whose first line is `$ piac ...` runs that command in the
directory holding the examples written so far, where `lib` is the
standard library when the test's data has it, and its output (stdout and
stderr) must match the lines after it. A later `$ piac ...` line in the
block is another command, run the same way and matched against the lines
after it. A line `...` in the expected output matches any number of lines,
and `{{regex}}` inside an expected line matches what that Python regular
expression matches, as in FileCheck: `z = {{[0-9]+}}` matches a
counterexample's witness, which may differ from run to run. A ```console
block whose first line is `$ pia ...` runs `pia` the same way, and `< file` on that line feeds the
file to its standard input. The page itself is in that directory too, so a
literate page (`*.pia.md`) can show `$ piac --verify page.pia.md` proving
its own ```pia blocks.

Every piac run gets the same deterministic solver limits as `pia_object`
(tools/piac/pia.bzl), unless its command line sets them, so whether a goal
is proved does not depend on how busy the machine is: `bazel test //...`
runs this test alongside everything else. It compiles for Apple silicon in
the same way, so the assembly a page shows does not depend on the host.
"""

import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

# The defaults of pia_object in tools/piac/pia.bzl, and the Apple silicon
# target, so that assembly a page shows is the same on every host (as in
# tests/lit/run_lit.sh). A command that names its own target overrides it.
SOLVER_LIMITS = ["--solver-rlimit=1200000000", "--solver-timeout=600000",
                 "--target=arm64-apple-macosx14.0.0", "--cpu=apple-m1"]


def with_limits(args):
    """`args` for piac, with SOLVER_LIMITS added where they are not set."""
    extra = [f for f in SOLVER_LIMITS
             if not any(a.startswith(f.split("=")[0] + "=") for a in args)]
    return extra + args


FENCE = re.compile(r"^(\s*)```(\w*)\s*$")
DIRECTIVE = re.compile(r"^<!--\s*(example|expect|untested|source|repl|flags|continues)\s*:\s*(.*?)\s*-->$")
PATTERN = re.compile(r"\{\{(.*?)\}\}")


def blocks(path):
    """Yields (line, info, directives, body) for each fenced block."""
    with open(path, encoding="utf-8") as f:
        lines = f.read().splitlines()
    directives = {}
    i = 0
    while i < len(lines):
        m = FENCE.match(lines[i])
        if not m:
            d = DIRECTIVE.match(lines[i].strip())
            if d:
                directives[d.group(1)] = d.group(2)
            elif lines[i].strip():
                directives = {}
            i += 1
            continue
        indent, info, start = m.group(1), m.group(2), i
        body = []
        i += 1
        while i < len(lines) and lines[i].strip() != "```":
            line = lines[i]
            body.append(line[len(indent):] if line.startswith(indent) else line)
            i += 1
        yield start + 1, info, directives, body
        directives = {}
        i += 1


def line_matches(expected, actual):
    """Matches one line, where `{{regex}}` in `expected` matches that regex."""
    if "{{" not in expected:
        return expected == actual
    parts = PATTERN.split(expected)
    # split puts the literal text at even indices and the regexes at odd.
    pattern = "".join(p if k % 2 else re.escape(p) for k, p in enumerate(parts))
    return re.fullmatch(pattern, actual) is not None


def matches(expected, actual):
    """Matches lines, where an expected `...` matches any run of lines."""
    if not expected:
        return not actual
    if expected[0] == "...":
        return any(matches(expected[1:], actual[k:]) for k in range(len(actual) + 1))
    return (bool(actual) and line_matches(expected[0], actual[0]) and
            matches(expected[1:], actual[1:]))


LIBRARY_DIR = "$(piac --library-dir)"


def library_dir(piac, folder):
    """What `$(piac --library-dir)` stands for, quoted for shlex."""
    if not folder:
        folder = subprocess.run([piac, "--library-dir"], capture_output=True,
                                text=True).stdout.strip()
    return shlex.quote(folder)


def is_command(line, pia):
    """Whether a console line is a command this test runs."""
    return line.startswith("$ piac") or bool(pia and line.startswith("$ pia "))


def proves(command, name, flags):
    """Whether the console line `command` runs `piac --verify` on the
    example `name` with every one of its `flags`."""
    argv = shlex.split(command[2:])
    return (argv[:1] == ["piac"] and "--verify" in argv and name in argv and
            all(f in argv for f in flags))


def check_command(piac, pia, tmp, command, body, want=None):
    """Runs a console block's `$ piac ...` or `$ pia ...` command in tmp and
    says how its output differs from body, or None when it matches. With
    `want`, the command proves an example in place of the example's own run,
    and must exit with that code too."""
    argv = shlex.split(command[2:])
    stdin = None
    if "<" in argv:
        k = argv.index("<")
        stdin = open(os.path.join(tmp, argv[k + 1]), encoding="utf-8")
        argv = argv[:k] + argv[k + 2:]
    tool = piac if argv[0] == "piac" else pia
    args = with_limits(argv[1:]) if tool == piac else argv[1:]
    run = subprocess.run([tool] + args, cwd=tmp, stdin=stdin,
                         capture_output=True, text=True)
    if stdin:
        stdin.close()
    actual = [l.rstrip() for l in (run.stdout + run.stderr).splitlines()]
    expected = [l.rstrip() for l in body]
    if want is not None and run.returncode != want:
        return (f"`{command[2:]}` exited {run.returncode}, expected {want}\n" +
                "\n".join(actual))
    if matches(expected, actual):
        return None
    return (f"output of `{command[2:]}` differs\n"
            "--- expected\n" + "\n".join(expected) +
            "\n--- actual\n" + "\n".join(actual))


def main():
    piac = os.path.abspath(sys.argv[1])
    docs = sys.argv[2:]
    pia = None
    if docs[:1] == ["--pia"]:
        pia = os.path.abspath(docs[1])
        docs = docs[2:]
    folder = None
    if docs[:1] == ["--library"]:
        folder = os.path.abspath(docs[1])
        docs = docs[2:]
    library = library_dir(piac, folder)
    failures = []
    checked = 0
    for doc in docs:
        with tempfile.TemporaryDirectory() as tmp:
            shutil.copy(doc, os.path.join(tmp, os.path.basename(doc)))
            # The standard library, as `lib/...`, for a page that builds
            # its modules' interfaces, as a reader at the repository's
            # root would (the test's data puts it in the runfiles).
            if os.path.isdir("lib"):
                os.symlink(os.path.abspath("lib"), os.path.join(tmp, "lib"))
            count = 0
            # The literate page's program so far, for `continues`.
            program = []
            every = list(blocks(doc))
            for _, info, directives, body in every:
                if "flags" in directives:
                    directives["flags"] = directives["flags"].replace(LIBRARY_DIR, library)
                if info == "console":
                    body[:] = [l.replace(LIBRARY_DIR, library) if is_command(l, pia) else l
                               for l in body]
            # Console lines that prove an earlier example, with the exit
            # code that example expects.
            deferred = {}
            for at, (line, info, directives, body) in enumerate(every):
                where = f"{doc}:{line}"
                if info == "pia":
                    program += body
                elif info == "ocaml":
                    if "source" in directives:
                        with open(directives["source"], encoding="utf-8") as f:
                            source = f.read().splitlines()
                        if source != body:
                            failures.append(
                                f"{where}: the block differs from {directives['source']}")
                    if "untested" in directives:
                        continue
                    if "repl" in directives:
                        with open(os.path.join(tmp, directives["repl"]), "w",
                                  encoding="utf-8") as f:
                            f.write("\n".join(body) + "\n")
                        continue
                    count += 1
                    name = directives.get("example", f"example{count}.pia")
                    text = program + body if "continues" in directives else body
                    with open(os.path.join(tmp, name), "w", encoding="utf-8") as f:
                        f.write("\n".join(text) + "\n")
                    want = 1 if directives.get("expect") == "fail" else 0
                    flags = shlex.split(directives.get("flags", ""))
                    later = [(l2 + k, cmd) for l2, i2, _, b2 in every[at + 1:]
                             if i2 == "console" and b2 and is_command(b2[0], pia)
                             for k, cmd in enumerate(b2)
                             if is_command(cmd, pia) and proves(cmd, name, flags)]
                    if later:
                        deferred[later[0]] = want
                        continue
                    run = subprocess.run([piac] + with_limits(flags + ["--verify", name]), cwd=tmp,
                                         capture_output=True, text=True)
                    checked += 1
                    if run.returncode != want:
                        failures.append(
                            f"{where}: piac --verify {name} exited {run.returncode}, "
                            f"expected {want}\n{run.stdout}{run.stderr}")
                elif info == "console" and body and is_command(body[0], pia):
                    # Each command line starts a command, whose output is
                    # the lines up to the next.
                    starts = [k for k, l in enumerate(body) if is_command(l, pia)]
                    for k, end in zip(starts, starts[1:] + [len(body)]):
                        checked += 1
                        failure = check_command(piac, pia, tmp, body[k], body[k + 1:end],
                                                deferred.get((line + k, body[k])))
                        if failure:
                            failures.append(f"{doc}:{line + k}: {failure}")
    for failure in failures:
        print(failure + "\n", file=sys.stderr)
    print(f"{checked} checks, {len(failures)} failed")
    return 1 if failures or checked == 0 else 0


if __name__ == "__main__":
    sys.exit(main())
