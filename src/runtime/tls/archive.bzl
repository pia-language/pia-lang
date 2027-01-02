"""plain_archive, for an archive that any C compiler's linker can read."""

def _plain_impl(settings, attr):
    return {
        # Machine code, not LLVM bitcode for a link of ours to optimise.
        "//command_line_option:features": settings["//command_line_option:features"] + ["-thin_lto"],
        # BoringSSL throws nothing. Without these its objects call the C++
        # library's exceptions, which a link with plain `cc` does not have.
        "//command_line_option:cxxopt": settings["//command_line_option:cxxopt"] + ["-fno-exceptions", "-fno-rtti"],
    }

_plain = transition(
    implementation = _plain_impl,
    inputs = ["//command_line_option:features", "//command_line_option:cxxopt"],
    outputs = ["//command_line_option:features", "//command_line_option:cxxopt"],
)

def _plain_archive_impl(ctx):
    [archive] = ctx.files.archive
    out = ctx.actions.declare_file("lib%s.a" % ctx.label.name)
    ctx.actions.symlink(output = out, target_file = archive)
    return [DefaultInfo(files = depset([out]))]

plain_archive = rule(
    implementation = _plain_archive_impl,
    attrs = {
        "archive": attr.label(
            mandatory = True,
            doc = "A cc_static_library.",
            cfg = _plain,
        ),
    },
    doc = "lib<name>.a: `archive`, built without LTO, exceptions or RTTI.",
)
