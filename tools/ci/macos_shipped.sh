#!/bin/sh
# The macOS checks that no Bazel test covers, for CI's first test shard and
# the iMac's nightly run (tools/imac/macos_tests.py):
#
#     tools/ci/macos_shipped.sh SCRATCH_DIR
#
# - `piac -g` (#658): lldb stops at a line of a Pia file and steps.
# - What a release ships links without Bazel (#895): a spread with the spread
#   runtime, and a spread on the GPU with the Metal shim, laid out as the
#   tarball is (package-macos runs the same test on the tarball).
#
# It replaces SCRATCH_DIR/pia-release-layout. Run it from the workspace.
set -eu
stage="${1:?usage: macos_shipped.sh SCRATCH_DIR}/pia-release-layout"

bazel build --config=ci \
  //tools/piac \
  //src/runtime/async:libmlir_async_runtime.dylib \
  //src/runtime/metal:pia_metal_shim \
  //src/embed:libpia.dylib //tools/pia:pia_shared \
  //tests/debug:fibres \
  //tests/debug:nested \
  //tests/debug:tasks

programs=$(bazel cquery --config=ci --output=files 'set(//tests/debug:fibres //tests/debug:nested //tests/debug:tasks)')
# Unquoted: one argument per program.
# shellcheck disable=SC2086
tests/debug/debugger_test.sh bazel-bin/tools/piac/piac \
  bazel-bin/src/runtime/async/libmlir_async_runtime.dylib $programs

rm -rf "$stage"
mkdir -p "$stage/lib"
cp -L bazel-bin/tools/piac/piac "$stage/"
cp -L bazel-bin/src/runtime/async/libmlir_async_runtime.dylib \
  bazel-bin/src/runtime/metal/libpia_metal_shim.a "$stage/lib/"
tools/release/add_embed.sh "$stage" bazel-bin/src/embed/libpia.dylib bazel-bin/tools/pia/pia_shared
tests/release/link_test.sh "$stage"
