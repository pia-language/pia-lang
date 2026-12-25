#!/bin/sh
# C code in packages: coal compiles the files and links the libraries that
# coal.toml names, for the program and for the tests, says at every build
# which they are and why, and takes a dependency's only if the package being
# built trusts it.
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

# Notes each run of the C compiler, which must not see the key that signs.
real=$(command -v cc)
cat >"$work/bin/cc" <<EOF
#!/bin/sh
[ -z "\${PIA_BUILDER_KEY:-}" ] || { echo "cc sees the key"; exit 1; }
echo "\$@" >>"$work/cc"
exec "$real" "\$@"
EOF
chmod +x "$work/bin/cc"
export PATH="$work/bin:$PATH" COAL_HOME="$work/home"
# A key in coal's own environment, as CI has, goes to nothing that it runs.
export PIA_BUILDER_KEY=outer

run() {
  want=$1
  shift
  got=0
  : >"$work/cc"
  "$coal" "$@" --library="$library" >"$work/log" 2>&1 || got=$?
  [ "$got" = "$want" ] || fail "coal $* exits $got, not $want"
}
says() { grep -qF -- "$1" "$work/log" || fail "it does not say: $1"; }
compiled() {
  n=$(grep -c -- "^-c " "$work/cc" || :)
  [ "$n" = "$1" ] || fail "it compiles $n C files, not $1"
}

cd "$work"
"$coal" new tally >"$work/log" 2>&1 || fail "coal new"
cd tally
mkdir -p c/include
cat >c/include/step.h <<'EOF'
#define STEP 2
EOF
cat >c/twice.c <<'EOF'
#include "include/step.h"
unsigned char tally_twice(unsigned char x) { return x * STEP; }
EOF
cat >src/Tally/Main.pia <<'EOF'
module Tally.Main
import Pia.Test.Gen.Gen as G
let twice (x : int{0..99}) : u8 ensures result = 2 * x = extern "tally_twice"
@test G.cases twice
let main () : u8 = if twice 21 = 42 then 0 else 1
EOF

# Not named in coal.toml, it is not there.
run 1 build
says "tally_twice"

# A C file, with a header beside it.
cat >>coal.toml <<'EOF'

[[c]]
source = "c/twice.c"
reason = "it is one line, and tested"
EOF
run 0 run
says "coal: not proved, trusted as C code: c/twice.c: it is one line, and tested"
compiled 1
run 0 build
says "coal: not proved, trusted as C code: c/twice.c: it is one line, and tested"
[ ! -s "$work/cc" ] || fail "it runs cc again, though nothing changed"
run 0 test
says "coal: tested 1 module, 0 failed"

# A change to the header makes it again, and a test sees what is wrong.
echo '#define STEP 3' >c/include/step.h
run 1 run
compiled 1
run 1 test
says "1 failed"

# C that does not compile stops the build.
echo '#define STEP' >c/include/step.h
run 1 check
says "coal: the C code does not compile"
echo '#define STEP 2' >c/include/step.h
run 0 run

# A library, instead.
"$real" -c -O2 -o "$work/twice.o" c/twice.c
rm -r c
mkdir c
ar rc c/libtwice.a "$work/twice.o"
sed -i.old 's/^source = .*/library = "c\/libtwice.a"/' coal.toml
run 0 run
says "trusted as C code: c/libtwice.a: it is"
compiled 0
run 0 test
says "coal: tested 1 module, 0 failed"

# In a dependency, it must be trusted here.
cd ..
"$coal" new app >"$work/log" 2>&1 || fail "coal new"
cat >tally/src/Tally/Twice.pia <<'EOF'
module Tally.Twice : Twice
interface Twice = sig
  let twice : (x : int{0..99}) -> u8
    ensures result = 2 * x
end
let c_twice (x : int{0..99}) : u8 ensures result = 2 * x = extern "tally_twice"
let twice (x : int{0..99}) : u8 = c_twice x
EOF
cd app
cat >src/App/Main.pia <<'EOF'
module App.Main
import Tally.Twice.Twice
let main () : u8 = if Tally.Twice.twice 4 = 8 then 0 else 1
EOF
printf '\n[dependencies]\ntally = { path = "../tally" }\n' >>coal.toml
run 1 build
says "coal: tally has C code, which no proof covers"
sed -i.old 's/"..\/tally" }/"..\/tally", trust-c = "we wrote it" }/' coal.toml
run 0 run
says "coal: coal.toml trusts the C code of tally: we wrote it"
says "trusted as C code: ../tally/c/libtwice.a: it is"
echo ok
