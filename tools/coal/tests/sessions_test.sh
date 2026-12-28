#!/bin/sh
# A package that imports Pia.Repl: coal links it with the library that came
# with piac, says that the program trusts it, runs and tests it, and links it
# into no other program.
set -eu
here=$(pwd)
coal=$here/$1
piac=$here/$2
cert=$here/$3
embed=$here/$4
library=$here/${5%/Pia/Repl.pia}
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
cp -L "$embed" "$tools/lib/"
chmod 755 "$tools/piac" "$tools/pia-cert"
export PATH="$tools:$PATH" COAL_HOME="$work/home"

run() {
  want=$1
  shift
  got=0
  "$coal" "$@" >"$work/log" 2>&1 || got=$?
  [ "$got" = "$want" ] || fail "coal $* exits $got, not $want"
}
says() { grep -qF -- "$1" "$work/log" || fail "it does not say: $1"; }
trusts="coal: not proved, trusted as C code: libpia"

cd "$work"
run 0 new quote
cd quote
# Without `print`, whose modules this test does not have.
printf 'module Quote.Main\nlet main () : u8 = 0\n' >src/Quote/Main.pia
run 0 run --library="$library"
! grep -qF "$trusts" "$work/log" || fail "a program without sessions trusts libpia"

# In a module that main imports, so the calls are not in main's own object.
cat >src/Quote/Rule.pia <<'EOF'
module Quote.Rule : Rule
import Pia.Repl.Repl as R
import Pia.Core.Option.Optional
interface Rule = sig
  (** The price less what the rule in `text` takes off, or the full price if
      there is no such rule. *)
  let price : (text : [u8]) -> (cents : u16) -> u32
    ensures result <= cents
end
let rule = type (cents : u16) -> u32
  ensures result <= cents
R.exports "discount" rule
R.submits "add_default" "let discount (cents : u16) : u32 = 0"
let less (s : R.session) (text : [u8]) (cents : u16) : u32
  ensures result <= cents
= let _ = R.installed (R.redefine s text) in
  match discount s with
  | None -> cents
  | Some f -> cents - f cents
let price (text : [u8]) (cents : u16) : u32
= match R.options_new with
  | None -> cents
  | Some options ->
    (let made = R.start options in
     R.options_free options;
     match made with
     | None -> cents
     | Some s ->
       (let ready = R.installed (add_default s) in
        let p : u32 = (if ready then less s text cents else cents) in
        R.finish s;
        p))
EOF
cat >src/Quote/Main.pia <<'EOF'
module Quote.Main
import Quote.Rule.Rule
let main (args : [[u8]]) : u8
= if len args = 2 && Quote.Rule.price args.[1] 100 = 90 then 0 else 1
EOF
run 0 run --library="$library" "let discount (cents : u16) : u32 = cents / 10"
says "$trusts"
# This one could take off more than the price, so the session refuses it.
run 1 run --library="$library" "let discount (cents : u16) : u32 = 10"

# A test that calls it.
mkdir -p tests/Quote
cat >tests/Quote/Full.pia <<'EOF'
module Quote.Full
import Pia.Test.Gen.Gen as G
import Quote.Rule.Rule
let none (cents : u16) : u32
= let text : [u8; 1] = [63] in Quote.Rule.price text.[0 .. 1] cents
@test G.examples none [[80; 80]; [0; 0]]
EOF
run 0 test --library="$library"
says "coal: tested 1 module, 0 failed"

# A toolchain without the library.
rm "$tools"/lib/libpia.*
rm -r build
run 1 build --library="$library"
says "coal: the link failed"
echo ok
