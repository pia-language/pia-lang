"""Bazel rules for compiling Pia programs with piac."""

load("@rules_cc//cc:defs.bzl", "cc_binary", "cc_test")
load("@bazel_skylib//rules:common_settings.bzl", "BuildSettingInfo")
load(":targets.bzl", "PIAC_TARGET_FLAGS")

# Solver threads for each piac action. By default piac uses one per core, so
# a build running several Pia actions at once oversubscribed the machine many
# times over. The result does not depend on it: the rlimit decides each goal.
PIAC_JOBS = 2

def _piac_resources(_os, _inputs):
    # Tells Bazel's scheduler that a compile takes PIAC_JOBS cores, so
    # --local_resources=cpu=N runs N / PIAC_JOBS of them at once.
    return {"cpu": PIAC_JOBS}

def pia_object(
        name,
        src,
        embeds = [],
        allow_unproved = [],
        opt_level = None,
        solver_rlimit = 1200000000,
        solver_timeout_ms = 600000,
        **kwargs):
    """Proves a Pia file and compiles it to an object file, `<name>.o`, for
    the platform being built for (tools/piac/targets.bzl).

    piac refuses to compile a program with a failed or unproved goal, so the
    build fails unless every goal is proved, or accepted by one of
    `allow_unproved` (each passed as `--allow-unproved=<spec>`).

    Each obligation gets `solver_rlimit` units of Z3's deterministic resource
    limit (`--solver-rlimit`). The rlimit, not the wall clock, decides whether
    a goal is proved, so the result does not depend on how loaded the machine
    is. The default is about 20 times the costliest goal in the repository,
    as measured by `piac --solver-cost` (docs/verifier.md, "Timeouts").

    `opt_level`, when set, is piac's `-O<n>`; piac's own default is `-O3`.
    Under `bazel build -c dbg` it also gets `-g`, and `-O0` unless
    `opt_level` is set, as pia_library and pia_link do.

    `solver_timeout_ms` is only a last-resort safety net against a query
    that runs for a long time without spending its rlimit; it should never
    be what decides a goal.

    Put the result in the `srcs` of a cc_library or cc_binary to call the
    program's functions from C (docs/codegen.md, "C ABI").
    """
    flags = " ".join(["--allow-unproved=" + spec for spec in allow_unproved] +
                     ["--solver-rlimit=%d" % solver_rlimit,
                      "--solver-timeout=%d" % solver_timeout_ms,
                      "--jobs=%d" % PIAC_JOBS] +
                     (["-O%d" % opt_level] if opt_level != None else []))

    # Under `-c dbg`, `-g`, and `-O0` unless `opt_level` asks for another.
    flags += ' $$([ "$(COMPILATION_MODE)" = dbg ] && echo "-g%s")' % (
        " -O0" if opt_level == None else ""
    )
    if embeds:
        embed_locs = " ".join(["$(locations %s)" % e for e in embeds])
        cmd = (
            'embed_flags=""; ' +
            'for f in %s; do embed_flags="$$embed_flags --embed=$$(basename "$$f")=$$f"; done; ' % embed_locs +
            '$(location //tools/piac) --emit=obj %s $$embed_flags ' % flags +
            PIAC_TARGET_FLAGS +
            ' -o $@ $(location %s)' % src
        )
    else:
        cmd = "$(location //tools/piac) --emit=obj %s " % flags + PIAC_TARGET_FLAGS + " -o $@ $<"
    native.genrule(
        name = name,
        srcs = [src] + list(embeds),
        outs = [name + ".o"],
        cmd = cmd,
        tools = ["//tools/piac"],
        **kwargs
    )

def _target_args(ctx):
    """piac's --target and --cpu for the platform being built for, as in
    PIAC_TARGET_FLAGS (a rule cannot read a select from a .bzl constant)."""
    linux = ctx.attr._linux[platform_common.ConstraintValueInfo]
    x86_64 = ctx.attr._x86_64[platform_common.ConstraintValueInfo]
    if ctx.target_platform_has_constraint(linux) and ctx.target_platform_has_constraint(x86_64):
        return ["--target=x86_64-unknown-linux-gnu", "--cpu=x86-64-v3"]
    return ["--target=arm64-apple-macosx14.0.0", "--cpu=apple-m1"]

def _heap_args(ctx):
    """`--heap-bytes` when the build sets //tools/piac:heap_bytes (#1375):
    the address space the default heaps reserve, in place of the target
    model's `heap_bytes`. It applies to every module of the build, the
    library's heap included, so a whole program agrees on it."""
    n = ctx.attr._heap_bytes[BuildSettingInfo].value
    if n:
        return ["--heap-bytes=%d" % n]
    return []

def _debug_args(ctx):
    """`-g -O0` under `bazel build -c dbg`, as Bazel gives C and C++ (#658):
    the objects carry DWARF for gdb and lldb, and the code is as written, so
    a debugger steps line by line. Only the target configuration's mode
    counts, so piac itself, a tool, stays optimised. A module whose rule says
    `debug` gets them in every mode, and one that says `debug_opt_level` that
    `-O` with them."""
    if ctx.var.get("COMPILATION_MODE") == "dbg" or getattr(ctx.attr, "debug", False):
        return ["-g", "-O%d" % getattr(ctx.attr, "debug_opt_level", 0)]
    return []

PiaInfo = provider(
    doc = "A Pia module built by pia_library (ADR 0039).",
    fields = {
        "interfaces": "The directory of the module's `.piai` interface artifacts.",
        "all_interfaces": "A depset of the interface directories of the module and of every module it imports.",
        "objects": "A depset of the object files of the module and of every module it imports.",
        "bitcode": "A depset of the unoptimised LLVM bitcode of the module and of every module it imports, which pia_link optimises as one unit.",
        "parts": "A depset of structs, one for the module and for every module it imports, with its `bitcode`, `interfaces` and import list (`imports`), for pia_library_folder.",
    },
)

def _dep_interfaces(ctx, imported):
    """The interface directories of the modules `deps` import in turn,
    which piac reads only for the definitions the deps export (#1383): the
    module itself still sees only its deps' interfaces."""
    direct = {d.path: True for d in imported}
    every = depset(transitive = [dep[PiaInfo].all_interfaces for dep in ctx.attr.deps])
    return [d for d in every.to_list() if d.path not in direct]

def _signed_proofs(ctx, piac, common, inputs, src, obj, bc, goals):
    """With //tools/piac:builder_key set, the actions that prove and compile
    the module (ADR 0115, decision 8 and amendment 1), in place of
    PiaCompile. PiaEncode runs the front end once: it writes the goal files,
    the signed manifest, and the object, bitcode and goal report compiled
    as if every goal held. PiaSolve decides the goal files and signs the
    verdicts; its key is the goal files and pia-solve, so a compiler change
    that leaves the goals byte-identical finds its verdicts in the cache.
    PiaCheck (`piac --check-proofs`, seconds, no front end, no solver)
    gives the object, bitcode and report only if every goal the manifest
    lists has a signed proof; PiaLink refuses bitcode it has not marked
    checked (#1690). Returns False when there is no builder key, and
    PiaCompile runs instead."""
    key = ctx.attr._builder_key[BuildSettingInfo].value
    if not key:
        return False
    name = ctx.label.name
    goal_files = ctx.actions.declare_directory(name + ".goal_files")
    manifests = ctx.actions.declare_directory(name + ".manifests")
    encoded_obj = ctx.actions.declare_file(name + ".encoded.o")
    encoded_bc = ctx.actions.declare_file(name + ".encoded.bc")
    encoded_goals = ctx.actions.declare_file(name + ".encoded.goals")
    ctx.actions.run(
        executable = piac,
        arguments = [
            "--emit=goals",
            "--as-obj",
            "--signer=" + key,
            "--goals=" + manifests.path,
            "--obj=" + encoded_obj.path,
            "--bitcode=" + encoded_bc.path,
            "--report=" + encoded_goals.path,
            "-o",
            goal_files.path,
        ] + common + [src.path],
        inputs = inputs,
        outputs = [goal_files, manifests, encoded_obj, encoded_bc, encoded_goals],
        mnemonic = "PiaEncode",
        resource_set = _piac_resources,
        progress_message = "Encoding and compiling %s" % src.short_path,
    )
    verdicts = ctx.actions.declare_directory(name + ".verdicts")
    ctx.actions.run(
        executable = ctx.executable._pia_solve,
        arguments = [
            "--signer=" + key,
            "--jobs=%d" % PIAC_JOBS,
            "--solver-timeout=%d" % ctx.attr.solver_timeout_ms,
            "-o",
            verdicts.path,
            goal_files.path,
        ],
        inputs = [goal_files],
        outputs = [verdicts],
        mnemonic = "PiaSolve",
        resource_set = _piac_resources,
        progress_message = "Solving the goals of %s" % src.short_path,
    )
    ctx.actions.run(
        executable = piac,
        arguments = [
            "--check-proofs",
            encoded_obj.path,
            "--goals=" + manifests.path,
            "--proofs=" + verdicts.path,
            "--report-from=" + encoded_goals.path,
            "--report=" + goals.path,
            "--bitcode-from=" + encoded_bc.path,
            "--bitcode=" + bc.path,
            "-o",
            obj.path,
        ],
        inputs = [encoded_obj, encoded_bc, encoded_goals, manifests, verdicts],
        outputs = [obj, bc, goals],
        mnemonic = "PiaCheck",
        progress_message = "Checking the proofs of %s" % src.short_path,
    )
    return True

def _pia_library_impl(ctx):
    src = ctx.file.src
    piac = ctx.executable._piac

    embed_files = ctx.files.embeds
    seen_basenames = {}
    embed_args = []
    for f in embed_files:
        if f.basename in seen_basenames:
            fail("duplicate embedded file basename %r (%s and %s)" % (
                f.basename,
                seen_basenames[f.basename],
                f.short_path,
            ))
        seen_basenames[f.basename] = f.short_path
        embed_args.append("--embed=%s=%s" % (f.basename, f.path))
        if f.short_path != f.basename:
            embed_args.append("--embed=%s=%s" % (f.short_path, f.path))

    # The interfaces need only the source (plus `embeds` if an interface
    # explicitly exports an `@embed` binding, ADR 0070 section 5), and the
    # interfaces it imports, whose `@trusted` marks its own follow (ADR
    # 0098, section 5), so importers can start on them while this module is
    # still being proved.
    imported = [dep[PiaInfo].interfaces for dep in ctx.attr.deps]

    # Strict dependencies: a module sees the interfaces of the modules it
    # declares, never those they import in turn, nor any object file. Those
    # interfaces are read only for the definitions its deps export (#1383).
    deeper = _dep_interfaces(ctx, imported)

    # An exported definition that a metaprogram writes is made by running it
    # (#1863), as the compile does, so it is given the same target.
    interfaces = ctx.actions.declare_directory(ctx.label.name + ".piai")
    ctx.actions.run(
        executable = piac,
        arguments = ["--emit=interface", "-o", interfaces.path] +
                    _target_args(ctx) +
                    ["--iface-path=" + d.path for d in imported] +
                    ["--iface-dep-path=" + d.path for d in deeper] +
                    embed_args + [src.path],
        inputs = [src] + embed_files + imported + deeper,
        outputs = [interfaces],
        mnemonic = "PiaInterface",
        progress_message = "Writing the interfaces of %s" % src.short_path,
    )

    obj = ctx.actions.declare_file(ctx.label.name + ".o")
    bc = ctx.actions.declare_file(ctx.label.name + ".bc")

    # The goal report, as `piac --verify` prints it. A test of the module's
    # goals reads it (the `report` output group) instead of proving the
    # module a second time.
    goals = ctx.actions.declare_file(ctx.label.name + ".goals")
    # What the compile and, with a builder key, the encode step are given
    # alike, so that they list the same goals.
    common = _target_args(ctx)
    common += _debug_args(ctx)
    common += _heap_args(ctx)
    common += ["--iface-path=" + d.path for d in imported]
    common += ["--iface-dep-path=" + d.path for d in deeper]
    common += embed_args
    common += ["--allow-unproved=" + spec for spec in ctx.attr.allow_unproved]
    common += ["--lean-receipt=" + f.path for f in ctx.files.lean_receipts]
    evidence = [ctx.file.evidence] if ctx.file.evidence else []
    common += ["--evidence=" + f.path for f in evidence]
    common += [
        "--solver-rlimit=%d" % ctx.attr.solver_rlimit,
        "--solver-timeout=%d" % ctx.attr.solver_timeout_ms,
        "--jobs=%d" % PIAC_JOBS,
    ]
    inputs = [src] + imported + deeper + embed_files + ctx.files.lean_receipts + evidence
    if not _signed_proofs(ctx, piac, common, inputs, src, obj, bc, goals):
        args = ["--emit=obj", "-o", obj.path, "--bitcode=" + bc.path, "--report=" + goals.path]
        ctx.actions.run(
            executable = piac,
            arguments = args + common + [src.path],
            inputs = inputs,
            outputs = [obj, bc, goals],
            mnemonic = "PiaCompile",
            resource_set = _piac_resources,
            progress_message = "Proving and compiling %s" % src.short_path,
        )
    # What `coal` orders modules by, for pia_library_folder.
    imports = ctx.actions.declare_file(ctx.label.name + ".imports")
    ctx.actions.run(
        executable = piac,
        arguments = ["--emit=imports", "-o", imports.path, src.path],
        inputs = [src],
        outputs = [imports],
        mnemonic = "PiaImports",
        progress_message = "Listing the imports of %s" % src.short_path,
    )
    objects = depset([obj], transitive = [dep[PiaInfo].objects for dep in ctx.attr.deps])
    bitcode = depset([bc], transitive = [dep[PiaInfo].bitcode for dep in ctx.attr.deps])

    # The link check (docs/abi.md): every interface an object of this
    # module's closure was proved against is provided by another, with the
    # same hash. A validation action, so it runs whenever this target builds
    # but nothing waits for it.
    checked = ctx.actions.declare_file(ctx.label.name + ".cert-check")
    ctx.actions.run(
        executable = ctx.executable._pia_cert,
        arguments = ["check", "--stamp=" + checked.path] + [o.path for o in objects.to_list()],
        inputs = objects,
        outputs = [checked],
        mnemonic = "PiaCertCheck",
        progress_message = "Checking the certificates of %s" % src.short_path,
    )
    return [
        DefaultInfo(files = objects),
        PiaInfo(
            interfaces = interfaces,
            all_interfaces = depset([interfaces], transitive = [dep[PiaInfo].all_interfaces for dep in ctx.attr.deps]),
            objects = objects,
            bitcode = bitcode,
            parts = depset(
                [struct(bitcode = bc, interfaces = interfaces, imports = imports)],
                transitive = [dep[PiaInfo].parts for dep in ctx.attr.deps],
            ),
        ),
        OutputGroupInfo(
            interfaces = depset([interfaces]),
            report = depset([goals]),
            _validation = depset([checked]),
        ),
    ]

pia_library = rule(
    implementation = _pia_library_impl,
    doc = """Proves and compiles one Pia module, a file with a `module` header.

Its outputs are the object files of the module and of the modules it
imports, so a cc_library, cc_binary or cc_test can list it in `srcs` to call
its C entry points (docs/codegen.md, "C ABI").

Importers depend only on its interface artifacts, `<name>.piai/`, which
`piac --emit=interface` writes from the source and its deps' interfaces,
without proving it. A change that leaves
them byte-identical (a private item, a body, a comment) does not rebuild any
importer. Each `import M.I` must be provided by a module in `deps`: the
interfaces of modules further down are not visible (ADR 0039).

Its `report` output group is `<name>.goals`, the goal report of the
proof the build did, exactly as `piac --verify` prints it (`--report`). A
test of the module's goals checks that file rather than proving the
module again.

Under `bazel build -c dbg` the module is compiled with `-g -O0`, so its
object and bitcode carry DWARF for gdb and lldb (docs/codegen.md, "Debug
info").

`bazel build --//tools/piac:heap_bytes=<n>` sets how much address space
the default heaps reserve (`piac --heap-bytes`, #1375) for every
module of the build; 0, the default, keeps the target model's.

`embeds` declares binary files available to `@embed(file = "...")` (ADR 0070).
`allow_unproved`, `solver_rlimit` and `solver_timeout_ms` are as for
pia_object. `lean_receipts` are pia_lean_proof targets, whose receipts
prove the module's lemmas and models given `by lean` (ADR 0061).
`evidence` is the file `piac --test --evidence=FILE` wrote for this source:
the certificate then says how what rests on foreign code was tested (ADR
0102, section 8). The build fails if the source has changed since.
""",
    attrs = {
        "src": attr.label(allow_single_file = [".pia", ".pia.md"], mandatory = True),
        "deps": attr.label_list(providers = [PiaInfo]),
        "embeds": attr.label_list(allow_files = True),
        "allow_unproved": attr.string_list(),
        "debug": attr.bool(doc = "Compile with `-g -O0` in every mode, not only `-c dbg`."),
        "debug_opt_level": attr.int(doc = "The `-O` that goes with `-g` in a debug build. A function that a task waits in runs on the task's stack, so its `costs stack` bound has to hold there too, and code that is not optimised can need ten times as much."),
        "lean_receipts": attr.label_list(allow_files = True),
        "evidence": attr.label(allow_single_file = True),
        "solver_rlimit": attr.int(default = 1200000000),
        "solver_timeout_ms": attr.int(default = 600000),
        "_linux": attr.label(default = "@platforms//os:linux"),
        "_x86_64": attr.label(default = "@platforms//cpu:x86_64"),
        "_heap_bytes": attr.label(default = "//tools/piac:heap_bytes"),
        "_builder_key": attr.label(default = "//tools/piac:builder_key"),
        "_pia_solve": attr.label(
            default = "//tools/pia-solve",
            executable = True,
            cfg = "exec",
        ),
        "_piac": attr.label(
            default = "//tools/piac",
            executable = True,
            cfg = "exec",
        ),
        "_pia_cert": attr.label(
            default = "//tools/pia-cert",
            executable = True,
            cfg = "exec",
        ),
    },
)

def _pia_library_folder_impl(ctx):
    folder = ctx.actions.declare_directory(ctx.label.name)
    args = ctx.actions.args()
    args.add(folder.path)
    inputs = []
    for part in depset(transitive = [dep[PiaInfo].parts for dep in ctx.attr.deps]).to_list():
        files = [part.imports, part.bitcode, part.interfaces]
        for f in files:
            args.add(f.path)
        inputs += files
    ctx.actions.run_shell(
        command = """
out=$1; shift
while [ $# -gt 0 ]; do
  name=$(sed -n 's/^module //p' "$1")
  [ -n "$name" ] || { echo "$1 names no module" >&2; exit 1; }
  cp -L "$1" "$out/$name.imports"
  cp -L "$2" "$out/$name.bc"
  cp -L "$3"/*.piai "$out/"
  shift 3
done
chmod 644 "$out"/*
""",
        arguments = [args],
        inputs = inputs,
        outputs = [folder],
        mnemonic = "PiaLibraryFolder",
        progress_message = "Gathering the proved modules of %s" % ctx.label,
    )
    return [DefaultInfo(files = depset([folder]))]

pia_library_folder = rule(
    implementation = _pia_library_folder_impl,
    doc = """One flat folder with every module in the closure of `deps`, as a
toolchain ships them (ADR 0138, decision 7): `<Module>.bc`, its checked
bitcode, `<Module>.imports`, what `piac --emit=imports` lists, and
`<Module>.<Interface>.piai`. `pia-cert library` signs the list of them
beside the piac they are shipped with, and coal links from the folder what
the list says.
""",
    attrs = {"deps": attr.label_list(providers = [PiaInfo], mandatory = True)},
)

def _pia_link_impl(ctx):
    bitcode = depset(transitive = [dep[PiaInfo].bitcode for dep in ctx.attr.deps])
    obj = ctx.actions.declare_file(ctx.label.name + ".o")
    args = ctx.actions.args()
    args.add("--link")
    args.add("-o", obj)
    args.add_all(_target_args(ctx))
    args.add_all(_debug_args(ctx))
    runtime = ctx.attr._spread_runtime[PiaInfo].bitcode
    args.add_all(runtime, format_each = "--spread-runtime=%s")
    args.add_all(bitcode)
    ctx.actions.run(
        executable = ctx.executable._piac,
        arguments = [args],
        inputs = depset(transitive = [bitcode, runtime]),
        outputs = [obj],
        mnemonic = "PiaLink",
        progress_message = "Optimising %s as one unit" % ctx.label,
    )
    return [DefaultInfo(files = depset([obj]))]

pia_link = rule(
    implementation = _pia_link_impl,
    doc = """One object file for a program's Pia modules, optimised as one unit
(ADR 0076, step 6).

It links the unoptimised bitcode of every module in the closure of `deps`
(pia_library targets) and runs LLVM's -O3 pipeline over the whole, so a
call into another module inlines, and a loop around it vectorises, as
within one module; under `bazel build -c dbg` it keeps their debug info
and optimises nothing (`-g -O0`). Each module was proved when pia_library compiled it,
and its certificate and witness symbols come along unchanged. Put it in a
cc_library's or cc_binary's `srcs` in place of the pia_library targets,
never beside them, since it defines the same symbols. If one of them has a
`spread`, the modules that run one, `Pia.Task.Spread` and those under it, are
part of the unit too.
""",
    attrs = {
        "deps": attr.label_list(providers = [PiaInfo], mandatory = True),
        "_spread_runtime": attr.label(
            default = "//lib/Pia/Task:spread",
            providers = [PiaInfo],
        ),
        "_linux": attr.label(default = "@platforms//os:linux"),
        "_x86_64": attr.label(default = "@platforms//cpu:x86_64"),
        "_piac": attr.label(
            default = "//tools/piac",
            executable = True,
            cfg = "exec",
        ),
    },
)

def pia_binary(name, src, deps = [], embeds = [], cc_deps = [], **kwargs):
    """A program whose `main` is in the Pia file `src`, which may import `deps`.

    It is the module `<name>_main`, built by pia_library, with its whole
    closure optimised as one unit by pia_link, linked as a cc_binary with
    `cc_deps`, and with the runtime of a `spread`
    (//lib/Pia/Task:spread_runtime) for an object among them that has one.
    Other keyword arguments go to the cc_binary.
    """
    pia_library(
        name = name + "_main",
        src = src,
        deps = deps,
        embeds = embeds,
        tags = kwargs.get("tags", []),
        testonly = kwargs.get("testonly", False),
        target_compatible_with = kwargs.get("target_compatible_with", []),
    )
    pia_link(
        name = name + "_linked",
        deps = [":" + name + "_main"],
        tags = kwargs.get("tags", []),
        testonly = kwargs.get("testonly", False),
        target_compatible_with = kwargs.get("target_compatible_with", []),
    )
    cc_binary(
        name = name,
        srcs = [":" + name + "_linked"],
        deps = cc_deps + [Label("//lib/Pia/Task:spread_runtime")],
        **kwargs
    )

def _pia_test_harness_impl(ctx):
    src = ctx.file.src
    harness = ctx.actions.declare_file(ctx.label.name + ".c")
    obj = ctx.actions.declare_file(ctx.label.name + ".o")
    imported = [dep[PiaInfo].interfaces for dep in ctx.attr.deps]
    args = ["--test", "--harness=" + harness.path, "--test-object=" + obj.path]
    if ctx.attr.run_proved:
        args.append("--run-proved")
    rows = [ctx.file.cases] if ctx.file.cases else []
    for r in rows:
        # piac finds a test file's rows by its name.
        want = src.basename.removesuffix(".md").removesuffix(".pia") + ".cases.pia"
        if r.basename != want:
            fail("the case file of %s must be named %s, not %s" % (src.basename, want, r.basename))
        args.append("--cases=" + r.dirname)
    args += _target_args(ctx)
    args += ["--iface-path=" + d.path for d in imported]
    deeper = _dep_interfaces(ctx, imported)
    args += ["--iface-dep-path=" + d.path for d in deeper]
    args += ["--jobs=%d" % PIAC_JOBS, src.path]
    ctx.actions.run(
        executable = ctx.executable._piac,
        arguments = args,
        inputs = [src] + rows + imported + deeper,
        outputs = [harness, obj],
        mnemonic = "PiaTest",
        resource_set = _piac_resources,
        progress_message = "Proving %s and writing its run cases" % src.short_path,
    )
    objects = depset([harness, obj], transitive = [dep[PiaInfo].objects for dep in ctx.attr.deps])
    return [DefaultInfo(files = objects)]

pia_test_harness = rule(
    implementation = _pia_test_harness_impl,
    doc = """The run cases of a Pia test file (ADR 0093): `piac --test` proves
the file with its `@test` items, then writes `<name>.c`, the C harness, and
`<name>.o`, the file compiled with a caller for each run case. Its outputs are those
two and the object files of `deps` and the modules they import, which the
callers call through the Pia calling convention, so a cc_binary or cc_test
lists it in `srcs` with the C that defines the file's externs. pia_test
does that and runs it; use this rule directly for a harness whose cases
are meant to fail.
""",
    attrs = {
        "src": attr.label(allow_single_file = [".pia", ".pia.md"], mandatory = True),
        "deps": attr.label_list(providers = [PiaInfo]),
        "cases": attr.label(allow_single_file = [".cases.pia"]),
        "run_proved": attr.bool(default = False),
        "_linux": attr.label(default = "@platforms//os:linux"),
        "_x86_64": attr.label(default = "@platforms//cpu:x86_64"),
        "_piac": attr.label(
            default = "//tools/piac",
            executable = True,
            cfg = "exec",
        ),
    },
)

def pia_test(name, src, deps = [], srcs = [], run_proved = False, cases = None, **kwargs):
    """Runs the generated cases of the Pia test file `src` (ADR 0093).

    `src` imports `deps` (pia_library targets, Pia.Test.Gen's among them)
    and calls `G.cases`, `G.examples` and the other generators in `@test`
    items. piac proves it, and the test runs each run case: an extern's
    rows, each example, and with `run_proved` each row of a proved
    function, checking the ensures at run time on what the compiled code
    returned. `srcs` are C sources or objects that define the file's
    externs. `cases` is the file's case file, `<src>.cases.pia`, which
    `piac --test --cases=DIR` writes failing rows to: each row is checked
    again. Other keyword arguments go to the cc_test.
    """
    tags = kwargs.get("tags", [])
    compatible = kwargs.get("target_compatible_with", [])
    pia_test_harness(
        name = name + "_harness",
        src = src,
        deps = deps,
        run_proved = run_proved,
        cases = cases,
        tags = tags,
        target_compatible_with = compatible,
    )
    cc_test(
        name = name,
        srcs = [":" + name + "_harness"] + srcs,
        **kwargs
    )

# The bitcode of a file's `@anyorder` functions, which piac proves first, and
# that of what it imports.
def _anyorder_bitcode(ctx):
    src = ctx.file.src
    own = ctx.actions.declare_file(ctx.label.name + ".bc")
    imported = [dep[PiaInfo].interfaces for dep in ctx.attr.deps]
    deeper = _dep_interfaces(ctx, imported)
    args = ["--test", "--anyorder=" + own.path] + _target_args(ctx)
    args += ["--iface-path=" + d.path for d in imported]
    args += ["--iface-dep-path=" + d.path for d in deeper]
    args += ["--jobs=%d" % PIAC_JOBS, src.path]
    ctx.actions.run(
        executable = ctx.executable._piac,
        arguments = args,
        inputs = [src] + imported + deeper,
        outputs = [own],
        mnemonic = "PiaAnyOrder",
        resource_set = _piac_resources,
        progress_message = "Proving %s and compiling its @anyorder functions" % src.short_path,
    )
    return depset([own], transitive = [dep[PiaInfo].bitcode for dep in ctx.attr.deps])

def _pia_anyorder_test_impl(ctx):
    bitcode = _anyorder_bitcode(ctx)
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    lines = [
        "#!/bin/sh",
        "out=$('%s' --every-order --max-orders=%d%s 2>&1)" % (
            ctx.executable._piac.short_path,
            ctx.attr.max_orders,
            "".join([" '%s'" % f.short_path for f in bitcode.to_list()]),
        ),
        "status=$?",
        "echo \"$out\"",
    ]
    if ctx.attr.fails:
        lines += [
            "[ $status -ne 0 ] || { echo 'expected an order that fails'; exit 1; }",
            "echo \"$out\" | grep -qF -- '%s'" % ctx.attr.fails.replace("'", "'\\''"),
        ]
    else:
        lines.append("exit $status")
    ctx.actions.write(script, "\n".join(lines) + "\n", is_executable = True)
    return [DefaultInfo(
        executable = script,
        runfiles = ctx.runfiles(
            files = [ctx.executable._piac],
            transitive_files = bitcode,
        ).merge(ctx.attr._piac[DefaultInfo].default_runfiles),
    )]

pia_anyorder_test = rule(
    implementation = _pia_anyorder_test_impl,
    test = True,
    doc = """Runs the `@anyorder` functions of the Pia file `src` in every order (#81).

piac proves `src` and the modules `deps`, then `piac --every-order` runs each
marked function once for each way its threads' atomic reads and writes can
meet under the memory model. The test passes if each is true in all of them
and no two threads race. A file that is meant to go wrong names in `fails`
words that the report must hold. `max_orders` bounds the search of each
function, and the test fails when it is reached.
""",
    attrs = {
        "src": attr.label(allow_single_file = [".pia", ".pia.md"], mandatory = True),
        "deps": attr.label_list(providers = [PiaInfo]),
        "fails": attr.string(),
        "max_orders": attr.int(default = 1000000),
        "_linux": attr.label(default = "@platforms//os:linux"),
        "_x86_64": attr.label(default = "@platforms//cpu:x86_64"),
        "_piac": attr.label(
            default = "//tools/piac",
            executable = True,
            cfg = "exec",
        ),
    },
)

def _pia_calls_impl(ctx):
    bitcode = _anyorder_bitcode(ctx)
    out = ctx.actions.declare_file(ctx.label.name + ".lean")
    ctx.actions.run_shell(
        command = """
out=$1; shift
"$@" > "$out" 2>&1 || { cat "$out"; exit 1; }
""",
        arguments = [
            out.path,
            ctx.executable._piac.path,
            "--every-order",
            "--calls=" + ",".join(ctx.attr.functions),
        ] + [f.path for f in bitcode.to_list()],
        inputs = bitcode,
        tools = [ctx.executable._piac],
        outputs = [out],
        mnemonic = "PiaCalls",
        progress_message = "Reading the calls that %s makes" % ctx.file.src.short_path,
    )
    return [DefaultInfo(files = depset([out]))]

pia_calls = rule(
    implementation = _pia_calls_impl,
    doc = """Writes down what the calls of `functions` do to memory (#81).

The `@anyorder` functions of `src` are run in every order, as pia_anyorder_test
runs them, and must be true in each. `<name>.lean` is a Lean list, `calls`, of
each different call of the functions: its name, the numbers it was given and
returned, and its reads and writes, for a lean_check_test to compare with the
steps that a proof is about. Each function is named in full. It takes buffers of
atomic words, as in Pia.Task.Deque, and the words of the second are numbered on
from those of the first. Or it is generic, and its first argument holds the address
of a cell of 32 bytes of words with data after them, as in Pia.Sync.Handover.
""",
    attrs = {
        "src": attr.label(allow_single_file = [".pia", ".pia.md"], mandatory = True),
        "deps": attr.label_list(providers = [PiaInfo]),
        "functions": attr.string_list(mandatory = True),
        "_linux": attr.label(default = "@platforms//os:linux"),
        "_x86_64": attr.label(default = "@platforms//cpu:x86_64"),
        "_piac": attr.label(
            default = "//tools/piac",
            executable = True,
            cfg = "exec",
        ),
    },
)
