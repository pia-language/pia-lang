#!/bin/sh
# A release links what piac compiles without Bazel (#895): a spread with
# the shipped spread runtime, lib/libmlir_async_runtime, and on macOS a
# spread placed on the GPU with the Metal shim, lib/libpia_metal_shim.a,
# each with plain `cc` and run. So does a C program that embeds a session
# (docs/embedding.md), with lib/libpia and include/embed/pia.h. <dir> is laid out as a release tarball
# unpacks: piac, and lib/ beside it. CI runs this on every pull request
# with what the tests built, and on
# the tarball's own contents before it is published.
#
#   tests/release/link_test.sh <dir>
set -eu
dir=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
lib="$dir/lib"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

# tests/debug/smooth.pia: a spread over a buffer, which exits 0 when the
# cell it checks is right.
cp "$here/../debug/smooth.pia" .
"$dir/piac" --emit=obj -o smooth.o smooth.pia
cc -o smooth smooth.o -L"$lib" -lmlir_async_runtime -Wl,-rpath,"$lib" ||
  fail "smooth.pia did not link with $lib/libmlir_async_runtime"
./smooth || fail "smooth exited $?"
echo "ok: a spread links with lib/libmlir_async_runtime and runs"

# The `pia` tool runs from lib/libpia, also through a link, as pia-update
# installs it.
ln -s "$dir/pia" pia
[ "$(echo '20 + 22' | ./pia repl)" = "- : i32 = 42" ] || fail "pia does not run"
echo "ok: pia runs from lib/libpia"

# The same library embeds a session in a C program.
cc -o session "$here/session.c" -I"$dir/include" -L"$lib" -lpia -Wl,-rpath,"$lib" ||
  fail "session.c did not link with $lib/libpia"
./session || fail "session exited $?"
echo "ok: a C program embeds a session with lib/libpia"

[ "$(uname)" = Darwin ] || exit 0
# piac compiles a placed kernel with the Metal compiler, which Xcode ships
# as a separate component.
if ! xcrun -sdk macosx metal --version > /dev/null 2>&1; then
  echo "skipped: no Metal toolchain, so glow.pia is not compiled"
  exit 0
fi
cp "$here/glow.pia" .
"$dir/piac" --emit=obj -o glow.o glow.pia
cc -o glow glow.o -L"$lib" -lpia_metal_shim -lmlir_async_runtime \
  -Wl,-rpath,"$lib" -framework Metal -framework Foundation ||
  fail "glow.pia did not link with $lib/libpia_metal_shim.a"
./glow || fail "glow exited $?"
echo "ok: a spread on the GPU links with lib/libpia_metal_shim.a and runs"
