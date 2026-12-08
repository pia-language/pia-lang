"""The Bazel macro for one micro benchmark (ADR 0117, sections 1 and 2)."""

load("@rules_cc//cc:defs.bzl", "cc_binary", "cc_library")
load("@rules_rust//rust:defs.bzl", "rust_static_library")
load("@rules_shell//shell:sh_test.bzl", "sh_test")
load("//bench/codegen:flags.bzl", "C_OPTS", "FEATURES", "RUST_OPTS")
load("//tools/piac:pia.bzl", "pia_library", "pia_link")
load("//tools/piac:targets.bzl", "PIA_TARGETS")

def micro_benchmark(name, cases, pia, pia_deps, cpp = None, rust = None, cpp_variants = {}, check_n = 2):
    """Builds one Google Benchmark program per language, and a test that they agree.

    Each program is bench/micro/driver.cc linked with one language's cases:
    `<name>_pia` with the Pia module `pia` (linked with its `pia_deps` as one
    unit), `<name>_cpp` with `cpp`, and `<name>_rust` with `rust`, each of
    which defines `mb_<case>` for every MICRO_CASE line of the header
    `cases`. `cpp_variants` adds one more C++ program for each entry
    `<lang>: {"src": ..., "defines": [...], "deps": [...]}`, named
    `<name>_<lang>`, for the same cases on another library's container: a
    source can serve several, picking its container by a define. `<name>_test` runs each with `--check <check_n>` and checks that
    every case returns the same value in every language.
    tools/bench/micro_bench.py runs the programs.
    """
    cases_path = native.package_name() + "/" + cases
    copts = C_OPTS + [
        "-std=c++20",
        "-DMICRO_CASES=" + cases_path,
    ]
    pia_library(
        name = name + "_pia_lib",
        src = pia,
        deps = pia_deps,
        target_compatible_with = PIA_TARGETS,
    )
    pia_link(
        name = name + "_pia_obj",
        deps = [":" + name + "_pia_lib"],
        target_compatible_with = PIA_TARGETS,
    )
    langs = {"pia": [":" + name + "_pia_obj"]}
    if cpp:
        cc_library(
            name = name + "_cpp_cases",
            srcs = [cpp],
            copts = C_OPTS + ["-std=c++20"],
            features = FEATURES,
        )
        langs["cpp"] = []
    for lang, variant in cpp_variants.items():
        cc_library(
            name = name + "_" + lang + "_cases",
            srcs = [variant["src"]],
            copts = C_OPTS + ["-std=c++20"],
            local_defines = variant.get("defines", []),
            features = FEATURES,
            deps = variant.get("deps", []),
        )
        langs[lang] = []
    if rust:
        rust_static_library(
            name = name + "_rust_cases",
            srcs = [rust],
            crate_root = rust,
            edition = "2021",
            rustc_flags = RUST_OPTS,
        )
        langs["rust"] = []
    programs = []
    for lang, srcs in langs.items():
        deps = [
            "@google_benchmark//:benchmark",
            "//bench/micro:counters",
            "//third_party/valgrind:client_requests",
        ]
        if lang == "cpp" or lang in cpp_variants:
            deps.append(":" + name + "_" + lang + "_cases")
        if lang == "rust":
            deps.append(":" + name + "_rust_cases")
        cc_binary(
            name = name + "_" + lang,
            srcs = ["//bench/micro:driver.cc", cases] + srcs,
            copts = copts + ["-DMICRO_LANG=" + lang],
            features = FEATURES,
            deps = deps,
            target_compatible_with = PIA_TARGETS,
        )
        programs.append(":" + name + "_" + lang)
    sh_test(
        name = name + "_test",
        srcs = ["//bench/micro:same_output_test.sh"],
        args = [str(check_n)] + ["$(rootpath %s)" % p for p in programs],
        data = programs,
        target_compatible_with = PIA_TARGETS,
    )
