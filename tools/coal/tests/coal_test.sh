#!/bin/sh
# coal on small packages: it makes, builds and runs one, does nothing again
# for what it has, solves again only the goals that an edit changed, and
# links nothing with a goal that has no proof signed by this machine's key.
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

# run <want> <words>...: coal's exit status, and its words in $work/log.
run() {
  want=$1
  shift
  got=0
  "$coal" "$@" >"$work/log" 2>&1 || got=$?
  [ "$got" = "$want" ] || fail "coal $* exits $got, not $want"
}
# The main module of a new package prints, which takes the library. This test's
# toolchain has none (library_test.sh's does), so the package gets one without.
quiet() { printf 'module %s.Main\nlet main () : u8 = 0\n' "$2" >"$1/src/$2/Main.pia"; }
says() { grep -qF -- "$1" "$work/log" || fail "it does not say: $1"; }

cd "$work"
run 2
says "usage: coal new"
run 1 build
says "there is no coal.toml"

# A new package builds and runs.
run 0 new tally
[ -e tally/src/Tally/Main.pia ] || fail "no main"
run 2 new tally
says "coal.toml there already"
quiet tally Tally
cd tally
run 0 run
says "coal: made this machine's key"
says "1 module, 1 compiled"
run 0 build
says "1 module, 0 compiled; 0 new goals, 0 solved"

# Modules that import one another, and one of the library's.
cat >src/Tally/Count.pia <<'EOF'
module Tally.Count : Count

import Pia.Core.Ascii.Ascii

interface Count = sig
  (** How many digits w starts with. *)
  let digits : (w : [u8]) -> usize
    ensures result <= len w
end

let digits (w : [u8]) : usize
= let i : mutable usize = 0 in
  while i < len w && Pia.Core.Ascii.is_digit w.[i]
    invariant i <= len w
    decreases len w - i
  do i <- i + 1 done;
  i
EOF
cat >src/Tally/Main.pia <<'EOF'
module Tally.Main

import Tally.Count.Count

let main (args : [[u8]]) : u8
= if len args < 2 then 100
  else (let n = Tally.Count.digits args.[1] in if n < 100 then n else 99)
EOF
run 1 build
says "Tally.Count imports Pia.Core.Ascii, which is in neither"
run 3 run --library="$library" 123abc
says "3 modules, 3 compiled"
run 100 run --library="$library"
says "3 modules, 0 compiled"

# Everything it needs is in the store, so a removed build folder costs no
# proof.
rm -rf build
run 100 run --library="$library"
says "3 modules, 0 compiled"

# Only the module that changed is compiled, and only its new goals solved.
sed 's/if n < 100 then n else 99/if n < 50 then n else 49/' src/Tally/Main.pia >m
mv m src/Tally/Main.pia
run 3 run --library="$library" 123abc
says "3 modules, 1 compiled"

# What was damaged in the store is made again.
for f in "$COAL_HOME"/modules/*.bc; do echo x >>"$f"; done
run 3 run --library="$library" 123abc
says "3 modules, 3 compiled; "
says " 0 solved"

# The gate reads the verdicts again each time, so it stops a module that has
# lost one, and the module is proved again.
rm -r "$COAL_HOME/verdicts"
run 0 build --library="$library"
says "a goal has no signed proof, so the gate stays shut for Tally.Main"
says "3 modules, 3 compiled"
run 0 build --library="$library"
says "3 modules, 0 compiled"

# A goal that fails is named, and nothing is linked.
sed 's/if n < 50 then n else 49/n/' src/Tally/Main.pia >m
mv m src/Tally/Main.pia
rm -rf build
run 1 build --library="$library"
says "src/Tally/Main.pia:6:3: unproved: the value fits in u8"
says "Tally.Main is not proved; \`piac --verify --iface-path=build/iface src/Tally/Main.pia\` shows why"
[ ! -e build/bin/tally ] || fail "it linked an unproved program"

# A loop with no measure is nothing that a solver can prove. It builds once
# coal.toml accepts it with a reason, which every build says, and the object
# names it.
cat >src/Tally/Main.pia <<'EOF'
module Tally.Main

let half (n : u32) : u32
= let x : mutable u32 = n in
  while x > 100 do x <- x / 2 done;
  x

let main (args : [[u8]]) : u8
= if half 400 <= 200 then 7 else 0
EOF
run 1 build --library="$library"
says "the loop terminates"
cp coal.toml plain.toml
printf '\n[[allow-unproved]]\ngoal = "Tally.Main.half"\nreason = "it halves"\n' >>coal.toml
for compiled in 1 0; do
  run 7 run --library="$library"
  says "coal: accepted unproved in coal.toml: Tally.Main.half: it halves"
  says ", $compiled compiled"
  says "every goal but the accepted ones has a signed proof"
done
pia-cert dump build/obj/program.o >"$work/log"
says "trusted unproved at 5:3 in 'half': the loop terminates"
sed 's/Main.half/Mian.half/' coal.toml >m
mv m coal.toml
run 1 build --library="$library"
says "coal.toml accepts the goals of Tally.Mian.half, which is no function"
mv plain.toml coal.toml
run 1 build --library="$library"

# Imports in a circle are named.
cat >src/Tally/Other.pia <<'EOF'
module Tally.Other : Other
import Tally.Round.Round
interface Other = sig
  let one : (x : u8) -> u8
end
let one (x : u8) : u8 = x
EOF
sed 's/Tally.Other : Other/Tally.Round : Round/; s/Tally.Round.Round/Tally.Other.Other/; s/interface Other/interface Round/' \
  src/Tally/Other.pia >src/Tally/Round.pia
run 1 check --library="$library"
says "import one another in a circle:"

# A file beside a module that embeds it: a change to it makes the module
# again, and one to a file beside a package with no `@embed` does not.
cd "$work"
run 0 new words
cd words
printf 'abc' >src/Words/list.txt
cat >src/Words/Main.pia <<'EOF'
module Words.Main
let list : [u8] @embed(file = "list.txt")
let main () : u8 = if len list = 3 then 0 else 1
EOF
run 0 run
run 0 run
says "1 module, 0 compiled"
printf 'abcd' >src/Words/list.txt
run 1 run
says "1 module, 1 compiled"
rm src/Words/list.txt
run 1 build
says "embedded file 'list.txt' was not found"
cd ..
run 0 new plain
quiet plain Plain
cd plain
printf 'abc' >src/Plain/notes.txt
run 0 build
printf 'abcd' >src/Plain/notes.txt
run 0 build
says "1 module, 0 compiled"
cd ..

# A key that its owner minted signs in place of one that coal makes.
export COAL_HOME="$work/minted"
mkdir -p "$COAL_HOME/key"
pia-cert keygen --name=acme "$COAL_HOME/key/local.secret" "$COAL_HOME/key/local.pub" >/dev/null
id=$(sed -n 's/^id //p' "$COAL_HOME/key/local.pub")
run 0 new minted
quiet minted Minted
cd minted
run 0 run
says "1 module, 1 compiled"
! grep -q "made this machine's key" "$work/log" || fail "coal made a key beside the minted one"
[ "$(sed -n 's/^id //p' "$COAL_HOME/key/local.pub")" = "$id" ] || fail "coal replaced the minted key"
pia-cert dump "$COAL_HOME"/modules/*.o >"$work/log"
says "signer $id"
echo "ok"
