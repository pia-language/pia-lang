#!/bin/sh
# Adds the library that programs embed Pia sessions with, and the `pia` tool
# that runs from it, to a release that is laid out as its tarball unpacks
# (docs/embedding.md):
#
#   tools/release/add_embed.sh <dir> <libpia> <pia>
#
# <libpia> is //src/embed:libpia.so, or .dylib on macOS, and <pia> is
# //tools/pia:pia_shared.
set -eu
[ $# = 3 ] || { sed -n '2,9p' "$0" >&2; exit 2; }
dir=$1
here=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$dir/lib" "$dir/include/embed"
cp -L "$2" "$dir/lib/"
cp -L "$3" "$dir/pia"
cp "$here/src/embed/pia.h" "$dir/include/embed/"
chmod 644 "$dir/include/embed/pia.h"
chmod 755 "$dir/pia" "$dir/lib/${2##*/}"
