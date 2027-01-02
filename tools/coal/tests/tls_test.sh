#!/bin/sh
# A package that imports Pia.Tls.Session: coal links it with the BoringSSL that
# came with piac, with plain `cc`, says that the program trusts it, runs and
# tests it, and links it into no other program.
set -eu
here=$(pwd)
coal=$here/$1
piac=$here/$2
cert=$here/$3
tls=$here/$4
library=$here/${5%/Pia/Tls/Session.pia}
pems=$here/$(dirname "$6")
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
cp -L "$tls" "$tools/lib/"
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
trusts="coal: not proved, trusted as C code: BoringSSL"

cd "$work"
run 0 new lock
cd lock
# Without `print`, whose modules this test does not have.
printf 'module Lock.Main\nlet main () : u8 = 0\n' >src/Lock/Main.pia
run 0 run --library="$library"
! grep -qF "$trusts" "$work/log" || fail "a program without TLS trusts BoringSSL"

# In a module that main imports, so the calls are not in main's own object.
cp -L "$pems/host.pem" "$pems/host.key" "$pems/ca.pem" src/Lock/
cat >src/Lock/Hands.pia <<'EOF'
module Lock.Hands : Hands
import Pia.Tls.Session.Sessions as S
interface Hands = sig
  (** How many bytes a client's first message has, or 0. *)
  let hello : (host : [u8]) -> usize
    requires len host >= 1 && host.[len host - 1] = 0
  (** Whether BoringSSL takes our certificate and its key. *)
  let ready : () -> bool
end
let host_pem : [u8] @embed(file = "host.pem")
let host_key : [u8] @embed(file = "host.key")
let ca_pem : [u8] @embed(file = "ca.pem")
let first (s : inout mutable S.session) : usize
= match S.greet s with
  | Hungry -> (let buf : mutable [u8; 4096] = zeros in S.drain s buf.[0 .. 4096])
  | _ -> 0
let hello (host : [u8]) : usize
= match S.for_client ca_pem Http2 with
  | Err _ -> 0
  | Ok c ->
    (let made = S.call c host in
     S.forget c;
     match made with
     | Err _ -> 0
     | Ok s' -> (let s : mutable S.session = s' in let n = first s in S.close s; n))
let ready () : bool
= match S.for_server host_pem host_key Http2 with
  | Err _ -> false
  | Ok c -> (S.forget c; true)
EOF
cat >src/Lock/Main.pia <<'EOF'
module Lock.Main
import Lock.Hands.Hands
let main () : u8
= if Lock.Hands.ready () && Lock.Hands.hello "pia.test\0" > 100 then 0 else 1
EOF
run 0 run --library="$library"
says "$trusts"

# A test that calls it.
mkdir -p tests/Lock
cat >tests/Lock/Says.pia <<'EOF'
module Lock.Says
import Pia.Test.Gen.Gen as G
import Lock.Hands.Hands
let long (x : u8) : bool = Lock.Hands.hello "pia.test\0" > x
@test G.examples long [[100; true]]
EOF
run 0 test --library="$library"
says "coal: tested 1 module, 0 failed"

# A toolchain without the library.
rm "$tools"/lib/libpia_tls.a
rm -r build
run 1 build --library="$library"
says "coal: the link failed"
echo ok
