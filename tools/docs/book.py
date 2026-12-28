#!/usr/bin/env python3
"""Checks that a pull request which adds a way to use Pia updates the book.

Usage: python3 tools/docs/book.py [--base=<ref>] [--body-file=<path>]
       python3 tools/docs/book.py --self-test

The Pia book (docs/book/) teaches the language in order, so it goes out of
date in a way that tools/docs/check.py cannot see: a feature can be on a
reference page and in no chapter. A pull request that adds a row to the
feature index (docs/features.md) or a module to the library (lib/Pia) must
also change a page of the book. That is the chapter that teaches the
subject or, while that chapter is not written, its entry in
docs/book/outline.md. A change that gives nobody a new way to use Pia says
so on a line of its description:

    no-book: a faster proof of the same contract

It runs on every pull request in seconds (.github/workflows/book.yml),
which passes the description in the PR_BODY environment variable. Like
tools/migrate/check.py, it makes the missing piece impossible to forget,
not impossible to skip with a reason.

Exit status: 0 when the rule holds, 1 otherwise, with one line per problem.
"""

import argparse
import os
import re
import subprocess
import sys

BOOK = "docs/book/"
FEATURES = "docs/features.md"
MODULE = re.compile(r"^lib/Pia/.+\.pia$")
# `no-book:` and its reason on one line, so an empty one does not take the
# next line's text for its reason.
EXEMPT = re.compile(r"^[ \t]*no-book:[ \t]*(\S.*)$", re.MULTILINE)


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True,
                          cwd=os.path.dirname(os.path.abspath(__file__)))


def rows(text):
    """The features the index names: the first cell of each table row,
    where `\\|` is a bar inside a cell."""
    found = set()
    for line in text.splitlines():
        if line.startswith("| "):
            name = re.split(r"(?<!\\)\|", line)[1].strip()
            if name != "Feature" and name.strip("-: "):
                found.add(name)
    return found


def problems(changed, before, after, body):
    """What is missing, as lines: empty when the rule holds. `changed` is
    (status, path) for each file, `before` and `after` the feature index."""
    added = ["the module %s" % path for status, path in changed
             if status == "A" and MODULE.match(path)]
    # A reworded row is one gone and one new, and adds no feature.
    old, new = rows(before), rows(after)
    if len(new) > len(old):
        added += ["the feature \"%s\"" % name for name in sorted(new - old)]
    if not added:
        return []
    if any(path.startswith(BOOK) and status != "D"
           for status, path in changed):
        return []
    if EXEMPT.search(body or ""):
        return []
    return ["adds %s" % a for a in added] + [
        "but changes no page of the book. Teach it in the chapter it belongs "
        "to or, while that chapter is not written, add a line to its entry "
        "in docs/book/outline.md. If it gives nobody a new way to use Pia, "
        "say why on a line of the pull request's description: "
        "`no-book: <why>`."]


def self_test():
    one = "| Feature | Explained in |\n| --- | --- |\n| Loops | x |\n"
    two = one + "| `a \\| b` patterns | y |\n"
    reworded = one.replace("Loops", "Loops and measures")
    module = [("A", "lib/Pia/Core/New.pia")]
    chapter = [("M", "docs/book/outline.md")]
    index = [("M", FEATURES)]
    cases = [
        ([("M", "src/irgen/IRGen.cpp")], one, one, "", False),
        (index, one, two, "", True),
        (index + chapter, one, two, "", False),
        (index + [("D", "docs/book/old.md")], one, two, "", True),
        (index, one, reworded, "", False),
        (index, two, one, "", False),
        (module, one, one, "", True),
        (module + chapter, one, one, "", False),
        (module, one, one, "Adds it.\n\nno-book: internal to the heap\n",
         False),
        (module, one, one, "no-book:\nMore text\n", True),
        ([("M", "lib/Pia/Core/Order.pia")], one, one, "", False),
        ([("A", "lib/Pia/BUILD.bazel")], one, one, "", False),
    ]
    failed = 0
    for changed, before, after, body, fails in cases:
        if bool(problems(changed, before, after, body)) != fails:
            failed += 1
            print("book: self-test: %r with %r should %s" %
                  (changed, body, "fail" if fails else "pass"))
    print("book: self-test: %d of %d cases hold" %
          (len(cases) - failed, len(cases)))
    return 1 if failed else 0


def main():
    args = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    args.add_argument("--base", default="origin/main",
                      help="the branch the pull request merges into")
    args.add_argument("--body-file",
                      help="the pull request's description, instead of "
                      "$PR_BODY")
    args.add_argument("--self-test", action="store_true")
    opts = args.parse_args()
    if opts.self_test:
        return self_test()
    if opts.body_file:
        with open(opts.body_file, encoding="utf-8") as f:
            body = f.read()
    else:
        body = os.environ.get("PR_BODY", "")
    # Compare with where the branch left its base, so that features which
    # landed there since are not taken for this branch's.
    fork = git("merge-base", opts.base, "HEAD")
    if fork.returncode != 0:
        sys.exit("book: cannot find where this branch left %s: %s" %
                 (opts.base, fork.stderr.strip()))
    fork = fork.stdout.strip()
    diff = git("diff", "--name-status", "--no-renames", fork, "HEAD")
    if diff.returncode != 0:
        sys.exit("book: cannot diff against %s: %s" %
                 (opts.base, diff.stderr.strip()))
    changed = [(line[:1], line.split("\t", 1)[1])
               for line in diff.stdout.splitlines() if "\t" in line]
    found = problems(changed, git("show", "%s:%s" % (fork, FEATURES)).stdout,
                     git("show", "HEAD:%s" % FEATURES).stdout, body)
    for line in found:
        print("book: " + line)
    if not found:
        print("book: nothing new that the book lacks, or a reason is given")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
