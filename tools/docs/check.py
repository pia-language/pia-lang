#!/usr/bin/env python3
"""Checks that the public documentation (docs/, https://pia-lang.dev) keeps
up with what is built.

Usage: python3 tools/docs/check.py   (from anywhere in the repository)
       python3 tools/docs/check.py --write-released <version>

The examples inside the docs are run by //tests/docs:doc_examples_test
against the real piac. This script checks what that test cannot, without
building anything, so it runs on every pull request in seconds
(.github/workflows/docs-check.yml). It is the docs' counterpart of
tools/skills/check.py, which does the same for the agent skill pack.

The public docs are every Markdown page under docs/ except the decision
records in docs/adr/: an ADR records a design, it does not teach a user.

1. Every keyword the lexer knows, every flag piac and pia accept, every
   attribute the library, the examples and the feature tests use, and every
   lint is mentioned in code on some public page. A feature PR that adds
   one fails here until a page teaches it (or an exemption below says why
   it need not).
2. Every feature test, tests/verify/<feature>.pia, is named by some public
   page, usually docs/features.md, which links each feature to the page
   that explains it and to its working example. A feature PR adds a test,
   so it fails here until the docs point at the feature.
3. Every standard library module, lib/Pia/**.pia, is named on
   docs/library.md, the reference of the library as built.
4. Every public page with Pia examples (```ocaml or ```pia blocks, or a
   `$ piac` or `$ pia` console block) is run by a test in
   tests/docs/BUILD.bazel, or is listed below with the reason it is not.
5. Every relative link from a public page to a file outside docs/, such as
   ../tests/verify/loops.pia, names a file or directory that exists.
6. Every literate page, docs/**/*.pia.md with ```pia blocks, is built:
   it is the `src` of a pia_object or pia_library target in some
   BUILD.bazel, so `bazel build //...` proves it, or it proves itself with
   a `$ piac --verify [flags] <page>` console block on a page tests/docs
   runs. A
   language change that breaks a literate page then fails CI, and a new
   literate page cannot be added without a build.
7. The notes of the next minor release, docs/releases/<version>.md, name
   every keyword, flag, attribute, lint, library module and migration rule
   added since the last one. tools/docs/released.txt lists what the last
   minor release had, so a feature PR that adds a name fails here until the
   notes say what it is for. `python3 tools/docs/check.py --write-released
   <version>` writes that list once a minor release is out
   (docs/releasing.md).

Exit status: 0 when everything holds, 1 otherwise, with one line per
problem.
"""

import importlib.util
import os
import re
import subprocess
import sys

# What counts as "in code", and the contextual keywords, are the skill
# pack's (tools/skills/check.py), so the two checks agree.
_spec = importlib.util.spec_from_file_location(
    "skills_check", os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                 "..", "skills", "check.py"))
_skills = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_skills)
CONTEXTUAL, code_words = _skills.CONTEXTUAL, _skills.code_words

# Flags no user needs, and why.
FLAG_EXEMPT = {
    # Only for the memory-independence test of solver cost
    # (tests/verify/memory_independent_cost.pia).
    "--memory-ballast",
}

# Keywords that need no teaching of their own, and why.
KEYWORD_EXEMPT = {
    # `true` and `false` are values, not features.
    "true",
    "false",
}

# Attributes no user writes, and why.
ATTRIBUTE_EXEMPT = {
    # piac writes it in interface artifacts, and refuses it in source.
    "generic",
}

# Feature tests that test no feature of their own, and why.
VERIFY_EXEMPT = {
    # The bug fix of #2619: constant arrays of joined text read in a spec, no
    # feature.
    "joined_constants.pia",
    # The bug fix of #2076: a where read with the arguments of its type, no
    # feature.
    "where_type_args.pia",
    # The bug fix of #1838: goals that pia-solve refused, no feature.
    "goals_model_copy.pia",
    # Inputs of container_calls.pia: the toy module it imports and the
    # program whose error it checks, not features of their own.
    "stack.pia",
    "container_calls_bad.pia",
    # Input of concept_tuple_args.pia: the program whose error it checks.
    "concept_tuple_args_errors.pia",
    # The module that mutable_writes.pia imports.
    "mutable_writes_module.pia",
    # Inputs of cost_named.pia: the module it imports and the program
    # whose failing bounds it checks.
    "cost_named_steps.pia",
    "cost_named_bad.pia",
    # Inputs of cost_requirements.pia: the module it imports, its importer
    # and the program whose bounds fail.
    "cost_requirements_pair.pia",
    "cost_requirements_use.pia",
    "cost_requirements_bad.pia",
    # Input of cost_total.pia: the program whose failing bound it checks.
    "cost_total_bad.pia",
    # Input of cost_cap.pia: the program whose too-low ceiling it checks.
    "cost_cap_bad.pia",
    # An IRGen regression: a call to a function that takes a function
    # carries its `inout` argument out of a loop or branch.
    "hof_threaded.pia",
    # An IRGen regression (#922): a call with explicit type arguments,
    # `f<u8> g`, carries its `inout` argument out of a branch.
    "explicit_type_args_inout.pia",
    # IRGen regressions (#951, #952): an overloaded call borrows a linear
    # argument rather than consuming it, and a deferred move is checked
    # where it runs, at the scope's end.
    "borrow_overload_defer.pia",
    # An IRGen regression (#1063): an overloaded generic call borrows a
    # linear argument twice, as `for x in a & a` over one set does.
    "borrow_overload_generic.pia",
    # An IRGen regression: functions that take a function, overloaded on
    # the record type of a value argument, are told apart.
    "hof_overload.pia",
    # A verifier regression (#2001): the field buffers of a slice of records
    # have one length, also when a call returns it or a loop carries it.
    "slice_lengths.pia",
    # A verifier regression (#1191): a slice of records with 48 fields
    # shares one length without reading freed memory.
    "record_slice_many_fields.pia",
    # A parser regression (#259): where a contract clause ends.
    "body_after_ensures.pia",
    # A solver-cost regression: a goal costs the same in a large process.
    "memory_independent_cost.pia",
    # A soundness regression (#375): repeated pure calls in a contract agree.
    "pure_contract_calls.pia",
    # A soundness regression: a spec function's facts only where proved.
    "spec_arg_range.pia",
    # A completeness regression: slice elements keep their range in specs.
    "spec_slice_ranges.pia",
    # A completeness regression: a constant array passed as a slice is the
    # same term in a spec and in code, also under a quantifier.
    "const_array_views.pia",
    # A solver crash regression (#655): Z3's int-blasting of a model that
    # reads an array at a multiplied index (third_party/z3).
    "model_scaled_index.pia",
    # Two bugs of exported functions that use module state (#2052, #2064).
    "cost_exported_state.pia",
    "verify_only_state.pia",
}

# Public pages with Pia examples that tests/docs does not run, and why.
UNTESTED_PAGES = {
    # Built and run on the GPU by //examples/streams:placed, which only the
    # macOS CI job can run.
    "docs/placed.pia.md":
        "built by examples/streams/BUILD.bazel",
    "docs/pull_gpu.pia.md":
        "built by examples/streams/BUILD.bazel",
    # Built by //examples/streams:pull_spread and run by :streams_test.
    "docs/pull_spread.pia.md":
        "built by examples/streams/BUILD.bazel",
    # Design documents: their examples show syntax that is designed, much
    # of it not built yet. What is built is taught, and tested, on the tour.
    "docs/design.md": "design",
    "docs/meta.md": "design",
    "docs/stdlib.md": "design",
    "docs/concurrency.md": "design",
    # Compiler internals: fragments that show what a stage does.
    "docs/codegen.md": "internals",
    "docs/verifier.md": "internals",
}


def root():
    out = subprocess.run(["git", "rev-parse", "--show-toplevel"],
                         capture_output=True, text=True,
                         cwd=os.path.dirname(os.path.abspath(__file__)))
    return out.stdout.strip() if out.returncode == 0 else os.getcwd()


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def files_under(top, suffixes):
    found = []
    for d, _, names in os.walk(top):
        for n in names:
            if n.endswith(suffixes):
                found.append(os.path.join(d, n).replace(os.sep, "/"))
    return sorted(found)


def pia_code(path):
    """The code of a Pia file, without comments or string literals, so
    that an attribute named in a comment is not taken as used."""
    text = read(path)
    if path.endswith(".md"):
        text = "\n".join(re.findall(r"^```pia[^\n]*\n(.*?)^```", text,
                                    re.S | re.M))
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("*)", i):
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    code = re.sub(r'"(\\.|[^"\\\n])*"', '""', "".join(out))
    return re.sub(r"(^|\s)\\ .*", "", code, flags=re.M)


# Where piac and pia read their flags.
FLAG_SOURCES = ("tools/piac/piac.cpp", "tools/piac/TestRun.cpp",
                "tools/pia/pia.cpp")

# The names the last minor release had, one `<kind> <name>` a line after its
# version.
RELEASED = "tools/docs/released.txt"


def keyword_names():
    lexer = read("src/syntax/Lexer.cpp")
    table = lexer[lexer.find("keywords()"):]
    table = table[:table.find("};")]
    return re.findall(r'\{"([a-z]+)"', table) + CONTEXTUAL


def flag_names():
    """Each flag, with the source that reads it."""
    return [(f, tool) for tool in FLAG_SOURCES
            for f in sorted(set(re.findall(r'"(--[a-z][a-z-]*)', read(tool))))]


def attribute_names():
    """Each attribute in use, with a file that uses it."""
    sources = []
    for top in ("tests/verify", "lib", "examples", "tests/std",
                "tests/orders", "tests/modules"):
        sources += files_under(top, (".pia", ".pia.md"))
    attributes = {}
    for s in sources:
        for a in re.findall(r"(?<![\w$])@([a-z_]+)", pia_code(s)):
            attributes.setdefault(a, s)
    return attributes


def lint_names():
    lint = read("src/syntax/Lint.cpp")
    lint = lint[lint.find("lintNames()"):]
    return re.findall(r'"([a-z_]+)"', lint[:lint.find("};")])


def module_names():
    return [m[len("lib/"):-len(".pia")].replace("/", ".")
            for m in files_under("lib", (".pia",))]


def surface():
    """The names a user can write or meet, as (kind, name) pairs."""
    names = {("keyword", k) for k in keyword_names()}
    names |= {("flag", f) for f, _ in flag_names() if f not in FLAG_EXEMPT}
    names |= {("attribute", a) for a in attribute_names()
              if a not in ATTRIBUTE_EXEMPT}
    names |= {("lint", n) for n in lint_names()}
    names |= {("module", m) for m in module_names()}
    names |= {("migration", r) for r in
              re.findall(r"^\| `([a-z-]+)` \| `\d", read("docs/migrations.md"),
                         re.M)}
    return names


def minor(version):
    return tuple(int(n) for n in version.split(".")[:2])


def write_released(version):
    with open(RELEASED, "w", encoding="utf-8") as f:
        f.write(f"{version}\n")
        for kind, name in sorted(surface()):
            f.write(f"{kind} {name}\n")


def check_notes():
    """What the next minor release's notes leave out."""
    version, *lines = read(RELEASED).split("\n")
    released = {tuple(line.split(" ", 1)) for line in lines if line}
    added = sorted(surface() - released)
    coming = [v for v in
              (os.path.basename(p)[:-len(".md")]
               for p in files_under("docs/releases", (".md",)))
              if minor(v) > minor(version)]
    if not coming:
        if not added:
            return []
        return [f"docs/releases: {len(added)} name(s) were added since {version}, such as the {added[0][0]} `{added[0][1]}`, and no page says so; start the next minor release's notes, docs/releases/<version>.md, with a line in mkdocs.yml"]
    page = f"docs/releases/{min(coming, key=minor)}.md"
    text = read(page)
    words = code_words(text)
    problems = []
    for kind, name in added:
        shown = f"@{name}" if kind == "attribute" else name
        named = (f"`{name}`" in text if kind in ("module", "migration")
                 else shown in words)
        if not named:
            problems.append(f"{page}: the {kind} `{shown}` is new since {version} and the notes do not name it; say what it is for, and list it under \"Every new name\"")
    return problems


def main():
    top = root()
    os.chdir(top)
    if len(sys.argv) == 3 and sys.argv[1] == "--write-released":
        write_released(sys.argv[2])
        return 0
    if len(sys.argv) > 1:
        print(__doc__)
        return 1
    problems = []

    pages = [p for p in files_under("docs", (".md",))
             if not p.startswith("docs/adr/")]
    texts = {p: read(p) for p in pages}
    taught = set()
    for t in texts.values():
        taught |= code_words(t)
    everything = "\n".join(texts.values())

    # 1. Keywords, flags, attributes and lints.
    keywords = keyword_names()
    for k in keywords:
        if k not in taught and k not in KEYWORD_EXEMPT:
            problems.append(f"docs: the keyword `{k}` (src/syntax/Lexer.cpp) is in no public page's code; teach it (docs/tour.md, docs/grammar.md), or exempt it in tools/docs/check.py with a reason")
    flags = flag_names()
    for f, tool in flags:
        if f not in taught and f not in FLAG_EXEMPT:
            problems.append(f"docs: the flag `{f}` ({tool}) is in no public page's code; document it, or exempt it in tools/docs/check.py with a reason")
    attributes = attribute_names()
    for a, where in sorted(attributes.items()):
        if f"@{a}" not in taught and a not in ATTRIBUTE_EXEMPT:
            problems.append(f"docs: the attribute `@{a}` (used in {where}) is in no public page's code; teach it, or exempt it in tools/docs/check.py with a reason")
    lints = lint_names()
    idioms = read("docs/idioms.md")
    for name in lints:
        if name not in code_words(idioms):
            problems.append(f"docs/idioms.md: the lint `{name}` (src/syntax/Lint.cpp) is not in \"The lints\"")

    # 2. Feature tests.
    verify = [os.path.basename(f) for f in files_under("tests/verify", (".pia",))]
    for f in verify:
        if f"tests/verify/{f}" not in everything and f not in VERIFY_EXEMPT:
            problems.append(f"docs: tests/verify/{f} is named by no public page; add the feature to docs/features.md, with a link to the page that explains it, or exempt it in tools/docs/check.py with a reason")
    for f in sorted(VERIFY_EXEMPT):
        if f not in verify:
            problems.append(f"tools/docs/check.py: VERIFY_EXEMPT names tests/verify/{f}, which is gone")

    # 3. Library modules.
    library = read("docs/library.md")
    modules = module_names()
    for m in modules:
        if f"`{m}`" not in library:
            problems.append(f"docs/library.md: the module `{m}` (lib/{m.replace('.', '/')}.pia) is not listed")

    # 4. Pages with examples are tested.
    build = read("tests/docs/BUILD.bazel")
    example = re.compile(r"^\s*```(ocaml|pia)\s*$|^\s*\$ pia c?\b|^\s*\$ piac\b",
                         re.M)
    for p in pages:
        has_examples = example.search(texts[p]) is not None
        tested = f'"//docs:{p[len("docs/"):]}"' in build
        if has_examples and not tested and p not in UNTESTED_PAGES:
            problems.append(f"{p}: has Pia examples that no test runs; add it to DOCS in tests/docs/BUILD.bazel (and exports_files in docs/BUILD.bazel), or list it in UNTESTED_PAGES in tools/docs/check.py with a reason")
    for p in sorted(UNTESTED_PAGES):
        if p not in texts:
            problems.append(f"tools/docs/check.py: UNTESTED_PAGES names {p}, which is gone")
        elif f'"//docs:{p[len("docs/"):]}"' in build:
            problems.append(f"tools/docs/check.py: {p} is tested now; take it out of UNTESTED_PAGES")

    # 5. Links out of docs/.
    link = re.compile(r"\]\((\.\./[^)\s#]*)")
    for p in pages:
        for target in link.findall(texts[p]):
            path = os.path.normpath(os.path.join(os.path.dirname(p), target))
            if path.startswith("docs" + os.sep) or path == "docs":
                continue
            if not os.path.exists(path):
                problems.append(f"{p}: links to {target}, which does not exist")

    # 6. Literate pages are built.
    srcs = set()
    src_line = re.compile(r'src\s*=\s*"//docs:([^"]+\.pia\.md)"')
    for b in files_under(".", ("BUILD.bazel", "BUILD")):
        if "/." in b or b.startswith("./bazel-"):
            continue
        srcs.update(src_line.findall(read(b)))
    literate = [p for p in files_under("docs", (".pia.md",))
                if re.search(r"^```pia\b", read(p), re.M)]
    for p in literate:
        name = p[len("docs/"):]
        # `$ piac --verify [flags] page.pia.md`, flags such as the
        # --iface-path of the interfaces it imports.
        proves = re.compile(r"^\$ piac --verify( \S+)* " +
                            re.escape(os.path.basename(p)) + r"$", re.M)
        self_proved = (proves.search(read(p)) is not None
                       and f'"//docs:{name}"' in build)
        if name not in srcs and not self_proved:
            problems.append(f"{p}: a literate page that nothing builds; make it the src of a pia_object or pia_library (as examples/streams/BUILD.bazel does), or prove it whole with a `$ piac --verify {os.path.basename(p)}` block and add it to tests/docs/BUILD.bazel")

    # 7. The next release's notes.
    problems += check_notes()

    for p in problems:
        print(p)
    if problems:
        print(f"{len(problems)} problem(s); see tools/docs/check.py")
        return 1
    print(f"docs: {len(pages)} pages cover {len(keywords)} keywords, "
          f"{len(flags)} flags, {len(attributes)} attributes, {len(lints)} "
          f"lints, {len(verify) - len(VERIFY_EXEMPT)} feature tests and "
          f"{len(modules)} library modules; {len(literate)} literate pages "
          f"are built")
    return 0


if __name__ == "__main__":
    sys.exit(main())
