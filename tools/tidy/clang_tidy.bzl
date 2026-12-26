"""An aspect that runs clang-tidy over the C++ a change touches (#729).

`bazel build --aspects=//tools/tidy:clang_tidy.bzl%clang_tidy
--output_groups=clang_tidy --//tools/tidy:files=<a.cpp,...> //...` writes
what clang-tidy says about each listed file next to its target, with the
same flags, includes and defines its compile uses. The action never fails:
tools/tidy/run.py reads the reports and keeps only the diagnostics on lines
the change touched, as `git clang-format` does. Each report depends only on
the file and what it includes, so the remote cache keeps it until one of
those changes.

clang-tidy comes from the LLVM release the BuildBuddy toolchain compiles
with (--config=rbe), so it parses with the same Clang and resource headers.
"""

load("@bazel_skylib//rules:common_settings.bzl", "BuildSettingInfo")
load("@rules_cc//cc:action_names.bzl", "ACTION_NAMES")
load("@rules_cc//cc:find_cc_toolchain.bzl", "find_cpp_toolchain", "use_cc_toolchain")
load("@rules_cc//cc/common:cc_common.bzl", "cc_common")
load("@rules_cc//cc/common:cc_info.bzl", "CcInfo")

_SOURCE_EXTENSIONS = ["c", "cc", "cpp"]

# What .bazelrc's per_file_copt gives Pia's own C++, which an aspect cannot
# read; the last -std wins, as in a compile.
_CXX_STANDARD = "-std=c++23"

def _compile_flags(ctx, cc_toolchain, compilation_context):
    feature_configuration = cc_common.configure_features(
        ctx = ctx,
        cc_toolchain = cc_toolchain,
        requested_features = ctx.features,
        unsupported_features = ctx.disabled_features,
    )

    # A copt with a make variable or a location in it needs the rule's own
    # expansion; none of Pia's change how a file parses.
    copts = [c for c in getattr(ctx.rule.attr, "copts", []) if "$(" not in c]
    variables = cc_common.create_compile_variables(
        feature_configuration = feature_configuration,
        cc_toolchain = cc_toolchain,
        user_compile_flags = ctx.fragments.cpp.copts + ctx.fragments.cpp.cxxopts + copts,
        include_directories = compilation_context.includes,
        quote_include_directories = compilation_context.quote_includes,
        system_include_directories = compilation_context.system_includes,
        framework_include_directories = compilation_context.framework_includes,
        preprocessor_defines = depset(
            transitive = [compilation_context.defines, compilation_context.local_defines],
        ),
    )
    flags = cc_common.get_memory_inefficient_command_line(
        feature_configuration = feature_configuration,
        action_name = ACTION_NAMES.cpp_compile,
        variables = variables,
    )

    # ThinLTO and split DWARF change what a compile writes, not what it
    # reads, and clang-tidy writes nothing.
    return [
        f
        for f in flags
        if not f.startswith("-flto") and f != "-gsplit-dwarf"
    ] + ["-Wno-unknown-warning-option", "-Wno-unused-command-line-argument"]

def _clang_tidy_impl(target, ctx):
    if CcInfo not in target or not hasattr(ctx.rule.attr, "srcs"):
        return []
    wanted = ctx.attr._files[BuildSettingInfo].value
    if not wanted:
        return []
    own = [f for src in ctx.rule.attr.srcs for f in src.files.to_list() if f.is_source]
    srcs = [
        f
        for f in own
        if f.extension in _SOURCE_EXTENSIONS and f.path in wanted
    ]
    if not srcs:
        return []

    cc_toolchain = find_cpp_toolchain(ctx)
    compilation_context = target[CcInfo].compilation_context
    flags = _compile_flags(ctx, cc_toolchain, compilation_context)
    inputs = depset(
        own + [ctx.file._config],
        transitive = [compilation_context.headers, cc_toolchain.all_files],
    )
    reports = []
    for src in srcs:
        report = ctx.actions.declare_file(
            "{}.clang-tidy/{}.txt".format(ctx.label.name, src.short_path),
        )
        reports.append(report)
        args = ctx.actions.args()
        args.add(ctx.executable._clang_tidy)
        args.add(report)
        args.add("--config-file=" + ctx.file._config.path)
        args.add("--quiet")
        args.add(src)
        args.add("--")
        args.add_all(flags)
        if src.extension == "cpp":
            args.add(_CXX_STANDARD)

        # A file that does not parse is reported as clang-diagnostic-error
        # lines, which run.py treats like any other diagnostic.
        ctx.actions.run_shell(
            command = 'tidy="$1"; out="$2"; shift 2; "$tidy" "$@" > "$out" 2>&1 || true',
            arguments = [args],
            inputs = inputs,
            tools = [ctx.executable._clang_tidy],
            outputs = [report],
            mnemonic = "ClangTidy",
            progress_message = "clang-tidy %{label} " + src.short_path,
        )
    return [OutputGroupInfo(clang_tidy = depset(reports))]

clang_tidy = aspect(
    implementation = _clang_tidy_impl,
    fragments = ["cpp"],
    attrs = {
        "_clang_tidy": attr.label(
            default = "@llvm_rbe_llvm//:bin/clang-tidy",
            executable = True,
            cfg = "exec",
            allow_single_file = True,
        ),
        "_config": attr.label(
            default = "//:.clang-tidy",
            allow_single_file = True,
        ),
        "_files": attr.label(default = "//tools/tidy:files"),
    },
    toolchains = use_cc_toolchain(),
)
