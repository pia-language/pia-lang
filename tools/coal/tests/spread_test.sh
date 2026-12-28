#!/bin/sh
# Programs with a `spread`: coal links them with the runtime that came with
# piac, runs and tests them, and links nothing more into any other program.
set -eu
here=$(pwd)
coal=$here/$1
piac=$here/$2
cert=$here/$3
runtime=$here/$4
work=${TEST_TMPDIR:-$(mktemp -d)}
fail() {
  echo "FAIL: $*"
  [ ! -e "$work/log" ] || cat "$work/log"
  exit 1
}

# A toolchain as its download has it: piac, and lib/ beside it.
tools=$work/tools
mkdir -p "$tools/lib"
cp -L "$piac" "$tools/piac"
cp -L "$cert" "$tools/pia-cert"
cp -L "$runtime" "$tools/lib/"
chmod 755 "$tools/piac" "$tools/pia-cert"
real=$(command -v cc)
cat >"$tools/cc" <<EOF
#!/bin/sh
echo "\$@" >>"$work/cc"
exec "$real" "\$@"
EOF
chmod +x "$tools/cc"
export PATH="$tools:$PATH" COAL_HOME="$work/home"

run() {
  want=$1
  shift
  got=0
  : >"$work/cc"
  "$coal" "$@" >"$work/log" 2>&1 || got=$?
  [ "$got" = "$want" ] || fail "coal $* exits $got, not $want"
}
says() { grep -qF -- "$1" "$work/log" || fail "it does not say: $1"; }

cd "$work"
"$coal" new wide >"$work/log" 2>&1 || fail "coal new"
cd wide
# Without the library, which `print` needs (library_test.sh has it).
printf 'module Wide.Main\nlet main () : u8 = 0\n' >src/Wide/Main.pia
run 0 run
[ "$(grep -c pia_spread "$work/cc")" = 0 ] || fail "it links the runtime into a program with no spread"

# In a module that main imports, so the call is not in main's own object.
cat >src/Wide/Step.pia <<'EOF'
module Wide.Step : Step
interface Step = sig
  let step' : (xs : [u32]) -> (ys : out mutable [u32]) -> unit
    requires len ys = len xs
    ensures len ys = old (len ys)
end
let step' (xs : [u32]) (ys : out mutable [u32]) : unit
= spread i in 0 .. len xs do ys.[i] <- xs.[i] / 2 done
EOF
cat >src/Wide/Main.pia <<'EOF'
module Wide.Main
import Wide.Step.Step
let main () : u8 =
  let xs : [u32; 8] = [2; 4; 6; 8; 10; 12; 14; 16] in
  let ys : mutable [u32; 8] = zeros in
  Wide.Step.step' xs.[0 .. 8] ys.[0 .. 8];
  if ys.[0] = 1 && ys.[7] = 8 then 0 else 1
EOF
run 0 run
grep -q -- "-lpia_spread" "$work/cc" || fail "it does not link the runtime"
run 0 build
[ ! -s "$work/cc" ] || fail "it links again, though nothing changed"

# A test that calls it.
mkdir -p tests/Wide
cat >tests/Wide/Halves.pia <<'EOF'
module Wide.Halves
import Pia.Test.Gen.Gen as G
import Wide.Step.Step
let first (x : u32) : u32
= let xs : mutable [u32; 2] = [x; x] in
  let ys : mutable [u32; 2] = zeros in
  Wide.Step.step' xs.[0 .. 2] ys.[0 .. 2];
  ys.[0]
@test G.examples first [[8; 4]; [7; 3]]
EOF
run 0 test --library="$here/${5%/Pia/Test/Gen.pia}"
says "coal: tested 1 module, 0 failed"

# A toolchain without the runtime.
rm "$tools/lib/libpia_spread.a"
rm -r build
run 1 build
says "coal: the link failed"
echo ok
