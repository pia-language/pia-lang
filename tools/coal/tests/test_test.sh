#!/bin/sh
# `coal test`: it runs the @test items beside a package's code and the modules
# under its tests/, says what fails and fails with it. A package's own
# modules cannot import its tests, and a build leaves them out.
set -eu
here=$(pwd)
coal=$here/$1
piac=$here/$2
cert=$here/$3
library=$here/${4%/Pia/Core/Ascii.pia}
work=${TEST_TMPDIR:-$(mktemp -d)}
fail() {
  echo "FAIL: $*"
  [ ! -e "$work/log" ] || cat "$work/log"
  exit 1
}
mkdir -p "$work/bin"
ln -sf "$piac" "$work/bin/piac"
ln -sf "$cert" "$work/bin/pia-cert"
export PATH="$work/bin:$PATH" COAL_HOME="$work/home"
# A key in coal's own environment, as CI has, goes to nothing that it runs.
export PIA_BUILDER_KEY=outer

run() {
  want=$1
  shift
  got=0
  "$coal" "$@" --library="$library" >"$work/log" 2>&1 || got=$?
  [ "$got" = "$want" ] || fail "coal $* exits $got, not $want"
}
says() { grep -qF -- "$1" "$work/log" || fail "it does not say: $1"; }
hides() { ! grep -qF -- "$1" "$work/log" || fail "it says: $1"; }

cd "$work"
"$coal" new tally >"$work/log" 2>&1 || fail "coal new"
cd tally
# Without the library, which `print` needs (library_test.sh has it).
printf 'module Tally.Main\nlet main () : u8 = 0\n' >src/Tally/Main.pia
run 0 test
says "the package has no tests"

# Beside the code: in a module that imports another, and in the main one.
cat >src/Tally/Count.pia <<'EOF'
module Tally.Count : Count
import Pia.Core.Ascii.Ascii
import Pia.Test.Gen.Gen as G
interface Count = sig
  (** How many of a and b are digits. *)
  let digits : (a : u8) -> (b : u8) -> int{0..2}
end
let digits (a : u8) (b : u8) : int{0..2}
= let n : u8 = (if Pia.Core.Ascii.is_digit a then 1 else 0) in
  if Pia.Core.Ascii.is_digit b then n + 1 else n
@test G.examples digits [[48; 65; 1]; [48; 49; 2]]
EOF
cat >src/Tally/Main.pia <<'EOF'
module Tally.Main
import Tally.Count.Count
import Pia.Test.Gen.Gen as G
let twice (x : int{0..9}) : u8 ensures result = 2 * x = x + x
@test G.cases twice
let main () : u8 = if twice (Tally.Count.digits 48 65) = 2 then 0 else 1
EOF
run 0 test
says "coal: testing Tally.Count"
says "2 run cases: 2 passed, 0 failed, 0 not decided"
says "coal: testing Tally.Main"
says "coal: tested 2 modules, 0 failed"
hides ": proved: "
hides ": passed: "

# Under tests/: a module that imports the package's and a helper there.
mkdir -p tests/Tally/Tests
cat >tests/Tally/Tests/Bytes.pia <<'EOF'
module Tally.Tests.Bytes : Bytes
interface Bytes = sig
  let nine : (x : u8) -> u8
    ensures result = 57
end
let nine (x : u8) : u8 = 57
EOF
cat >tests/Tally/Tests/Counts.pia <<'EOF'
module Tally.Tests.Counts
import Tally.Count.Count
import Tally.Tests.Bytes.Bytes
import Pia.Test.Gen.Gen as G
let both (x : u8) : u8 = Tally.Count.digits x (Tally.Tests.Bytes.nine x)
@test G.examples both [[48; 2]; [65; 1]]
@test G.examples Tally.Count.digits [[47; 58; 0]]
EOF
run 0 test --jobs=2
says "coal: testing Tally.Tests.Counts"
says "3 run cases: 3 passed, 0 failed, 0 not decided"
says "coal: tested 4 modules, 0 failed"
run 0 run
says "built 4 modules" # Count, Main, Ascii and Gen: no test

# A case that fails is named, and is the only one.
sed -i.old 's/\[65; 1\]/[65; 2]/' tests/Tally/Tests/Counts.pia
run 1 test
says "tests/Tally/Tests/Counts.pia:6:7: failed: example 2: 'both' returned 1 at x = 65, where it expects 2"
says "coal: tested 4 modules, 1 failed"
run 0 build
sed -i.old 's/\[65; 2\]/[65; 1]/' tests/Tally/Tests/Counts.pia

# A goal that fails, in a test, stops it before anything runs.
cp tests/Tally/Tests/Bytes.pia "$work/bytes"
sed -i.old 's/: u8 = 57/: u8 = 56/' tests/Tally/Tests/Bytes.pia
run 1 test
says "Tally.Tests.Bytes is not proved"
hides "coal: testing"
cp "$work/bytes" tests/Tally/Tests/Bytes.pia

# What builds and runs a test does not see the key that signs.
real=$(command -v cc)
cat >"$work/bin/cc" <<EOF
#!/bin/sh
[ -z "\${PIA_BUILDER_KEY:-}" ] || { echo "cc sees the key"; exit 1; }
echo seen >>"$work/cc"
exec "$real" "\$@"
EOF
chmod +x "$work/bin/cc"
run 0 test
[ -s "$work/cc" ] || fail "no test was built with cc"

# The package cannot import a test, and one name has one file.
cp src/Tally/Main.pia "$work/main"
sed -i.old 's/^import Tally.Count.Count/&\nimport Tally.Tests.Bytes.Bytes/' src/Tally/Main.pia
run 1 test
says "Tally.Main imports Tally.Tests.Bytes, which is under tests/, so only tests may import it"
run 1 build
says "Tally.Main imports Tally.Tests.Bytes, which is in neither"
cp "$work/main" src/Tally/Main.pia
cp src/Tally/Count.pia tests/Tally/Count.pia
run 1 test
says "src/ and tests/ both have a file for Tally.Count"
echo ok
