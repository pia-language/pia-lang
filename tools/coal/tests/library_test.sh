#!/bin/sh
# coal beside a toolchain's proved library: a program that imports it proves
# and compiles only its own modules, and links the library's by the list that
# the builder signed. A file that differs from the list, a list for another
# piac or by another key, and a module that is not there all stop the build.
set -eu
here=$(pwd)
coal=$here/$1
real=$here/$2
piac=$here/$3
cert=$here/$4
library=$here/$5
secret=$here/$6
work=${TEST_TMPDIR:-$(mktemp -d)}
fail() {
  echo "FAIL: $*"
  [ ! -e "$work/log" ] || cat "$work/log"
  exit 1
}

# A toolchain as its download has it: piac finds lib/pia beside itself, so it
# has to be a file there and no link to one elsewhere.
tools=$work/tools
mkdir -p "$tools/lib"
cp -L "$piac" "$tools/piac"
cp -L "$cert" "$tools/pia-cert"
chmod 755 "$tools/piac" "$tools/pia-cert"
export PATH="$tools:$PATH" COAL_HOME="$work/home"
shelf=$tools/lib/pia
[ "$(piac --library-dir)" = "$(cd "$tools" && pwd -P)/lib/pia" ] || fail "piac looks in $(piac --library-dir)"
id=$(sed -n 's/^id //p' "$secret")
# Fills the shelf, and signs the list of it for the compiler $1.
stock() {
  rm -rf "$shelf"
  cp -RL "$library" "$shelf"
  chmod -R u+w "$shelf"
  PIA_BUILDER_KEY=$(cat "$secret") pia-cert library --signer="$id" --compiler="$1" "$shelf" >/dev/null
}

run() {
  want=$1
  program=$2
  shift 2
  got=0
  "$program" "$@" >"$work/log" 2>&1 || got=$?
  [ "$got" = "$want" ] || fail "coal $* exits $got, not $want"
}
says() { grep -qF -- "$1" "$work/log" || fail "it does not say: $1"; }

cd "$work"
run 0 "$coal" new greet
cd greet
# What `coal new` makes says hello, with the `print` that no import names.
run 1 "$coal" build
says "Greet.Main imports Pia.Io.Console, which is in neither"
stock "$tools/piac"
run 0 "$coal" run
says "Hello, world!"
says "modules, 1 compiled"
rm -rf "$shelf" build
cat >src/Greet/Main.pia <<'EOP'
module Greet.Main

import Pia.Core.Ascii.Ascii
import Pia.Sys.Fs.Fs

let word : [u8; 6] = [104; 101; 108; 108; 111; 10]

let main () : u8
= let out' : Pia.Sys.Fs.file = { raw = 1 } in
  let status : u8 = (match Pia.Sys.Fs.write_all out' word with
    | Ok -> if Pia.Core.Ascii.is_digit word.[0] then 1 else 7
    | Err _ -> 2) in
  match Pia.Sys.Fs.close out' with | Ok -> status | Err _ -> 3
EOP

# With no library, the import is nothing coal knows.
run 1 "$coal" build
says "Greet.Main imports Pia.Core.Ascii, which is in neither"

stock "$tools/piac"
run 7 "$coal" run
says "hello"
says "modules, 1 compiled"
run 7 "$coal" run
says "modules, 0 compiled"

# No other key than the builder's signs a toolchain's library, and the coal
# that ships trusts this test's no more than any other.
run 1 "$real" build
says "is not what the builder of this toolchain signed"

# Each kind of file is held to the list.
for f in Pia.Core.Ascii.bc Pia.Core.Ascii.Ascii.piai Pia.Core.Ascii.imports; do
  cp "$shelf/$f" "$work/kept"
  echo >>"$shelf/$f"
  rm -rf build
  run 1 "$coal" build
  says "$f is not what the builder of this toolchain signed"
  [ ! -e build/bin/greet ] || fail "it linked a library whose $f is not the listed one"
  cp "$work/kept" "$shelf/$f"
done
run 7 "$coal" run

# The list itself, and which piac it is for.
echo >>"$shelf/library.signed"
run 1 "$coal" build
stock "$tools/pia-cert"
run 1 "$coal" build
says "is not what the builder of this toolchain signed"
stock "$tools/piac"
run 7 "$coal" run

# A module that the library does not have.
rm "$shelf/Pia.Core.Ascii.imports"
run 1 "$coal" build
says "Greet.Main imports Pia.Core.Ascii, which is in neither"
echo "ok"
