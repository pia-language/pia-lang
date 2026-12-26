"""translations_test: compares piac's three translations of a module's spec
functions (ADR 0102, section 7)."""

load("@rules_cc//cc:defs.bzl", "cc_binary")
load("@rules_shell//shell:sh_test.bzl", "sh_test")
load("//tools/piac:pia.bzl", "PIAC_JOBS", "PiaInfo")

_ModuleInfo = provider(
    doc = "What a pia_library is built from.",
    fields = {
        "src": "The module's source.",
        "deps": "The pia_library targets it imports.",
    },
)

def _module_aspect_impl(_target, ctx):
    return [_ModuleInfo(src = ctx.rule.file.src, deps = ctx.rule.attr.deps)]

_module_aspect = aspect(
    implementation = _module_aspect_impl,
    doc = "Reads a pia_library's `src` and `deps`, so a test need not repeat them.",
)

def _translations_impl(ctx):
    if ctx.attr.module:
        src, deps = ctx.attr.module[_ModuleInfo].src, ctx.attr.module[_ModuleInfo].deps
    else:
        src, deps = ctx.file.src, ctx.attr.deps
    out = {
        ext: ctx.actions.declare_file("%s.%s" % (ctx.label.name, ext))
        for ext in ["c", "o", "lean", "json"]
    }
    imported = [dep[PiaInfo].interfaces for dep in deps]
    direct = {d.path: True for d in imported}
    every = depset(transitive = [dep[PiaInfo].all_interfaces for dep in deps])
    deeper = [d for d in every.to_list() if d.path not in direct]
    ctx.actions.run(
        executable = ctx.executable._compare,
        arguments = [
                        "write",
                        "--piac=" + ctx.executable._piac.path,
                        "--out=" + out["c"].path.removesuffix(".c"),
                        "--jobs=%d" % PIAC_JOBS,
                    ] + ["--iface-path=" + d.path for d in imported] +
                    ["--iface-dep-path=" + d.path for d in deeper] + [src.path],
        inputs = [src] + imported + deeper,
        outputs = out.values(),
        tools = [ctx.executable._piac],
        mnemonic = "PiaTranslate",
        progress_message = "Asking Z3 for the values of the spec functions of %s" % src.short_path,
    )

    # Lean runs where its toolchain was downloaded, as for pia_lean_proof. A
    # case it cannot decide is an error there, which the report counts.
    lean_files = ctx.attr._lean[DefaultInfo].files
    lean = [f for f in lean_files.to_list() if f.path.endswith("/bin/lean")]
    if len(lean) != 1:
        fail("the Lean toolchain has no bin/lean")
    said = ctx.actions.declare_file(ctx.label.name + ".said")
    ctx.actions.run_shell(
        command = '"$1" "$2" > "$3" 2>&1 || true',
        arguments = [lean[0].path, out["lean"].path, said.path],
        inputs = depset([out["lean"]], transitive = [lean_files]),
        outputs = [said],
        mnemonic = "LeanEval",
        progress_message = "Evaluating the spec functions of %s in Lean" % src.short_path,
        execution_requirements = {"no-remote-exec": "1"},
    )
    objects = depset(
        [out["c"], out["o"]],
        transitive = [dep[PiaInfo].objects for dep in deps],
    )
    return [
        DefaultInfo(files = objects),
        OutputGroupInfo(calls = depset([out["json"]]), said = depset([said])),
    ]

_translations = rule(
    implementation = _translations_impl,
    attrs = {
        "module": attr.label(providers = [PiaInfo], aspects = [_module_aspect]),
        "src": attr.label(allow_single_file = [".pia"]),
        "deps": attr.label_list(providers = [PiaInfo]),
        "_compare": attr.label(default = "//tools/translations:compare", executable = True, cfg = "exec"),
        "_piac": attr.label(default = "//tools/piac", executable = True, cfg = "exec"),
        "_lean": attr.label(default = "//third_party/lean:lean", cfg = "exec"),
    },
)

def translations_test(name, at_least, module = None, src = None, deps = [], **kwargs):
    """Checks that Z3, the compiled code and Lean agree on spec functions.

    Each spec function of the module is called with drawn arguments. Z3 gives
    its value, from the definitions piac asserts for it, and the compiled
    function and Lean's have to agree.

    Args:
      name: the test.
      at_least: how many functions have to be compared, so that a change that
        leaves them all out is seen.
      module: the pia_library whose functions are compared.
      src: a Pia file that no pia_library builds, in place of `module`.
      deps: the pia_library targets `src` imports.
      **kwargs: for the sh_test.
    """
    compatible = kwargs.get("target_compatible_with", [])
    _translations(
        name = name + "_made",
        module = module,
        src = src,
        deps = deps,
        target_compatible_with = compatible,
    )
    for group in ["calls", "said"]:
        native.filegroup(
            name = "%s_%s" % (name, group),
            srcs = [":" + name + "_made"],
            output_group = group,
            target_compatible_with = compatible,
        )
    cc_binary(
        name = name + "_run",
        srcs = [":" + name + "_made"],
        testonly = True,
        target_compatible_with = compatible,
        # On macOS a module that reaches a `@place(gpu)` kernel warms it when
        # the program loads, which is a call of the Metal shim.
        deps = select({
            "@platforms//os:macos": ["//src/runtime/metal"],
            "//conditions:default": [],
        }),
    )
    sh_test(
        name = name,
        srcs = ["//tools/translations:report.sh"],
        args = [
            "$(rootpath //tools/translations:compare)",
            "$(rootpath :%s_run)" % name,
            "$(rootpath :%s_calls)" % name,
            "$(rootpath :%s_said)" % name,
            "%d" % at_least,
        ],
        data = [
            ":%s_run" % name,
            ":%s_calls" % name,
            ":%s_said" % name,
            "//tools/translations:compare",
        ],
        **kwargs
    )
