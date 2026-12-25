#!/bin/sh
# Signed verdicts (ADR 0115, decision 8). With --signer and the builder's
# key in PIA_BUILDER_KEY, every verdict names its goal file's SHA-256 and
# ends in that key's seal; told to sign without the key, or with another
# key, pia-solve writes no verdict and fails.
set -eu
piac=$1
solve=$2
cert=$3
file=$4
work=${TEST_TMPDIR:-$(mktemp -d)}
fail() {
  echo "FAIL: $*"
  exit 1
}
"$cert" keygen --name=test-builder "$work/builder.secret" "$work/builder.pub" >"$work/keygen.out"
id=$(sed -n 's/^key //p' "$work/keygen.out")
[ -n "$id" ] || fail "pia-cert keygen printed no key id"
"$cert" keygen "$work/other.secret" "$work/other.pub" >/dev/null
"$piac" --emit=goals -o "$work/goals" "$file" >/dev/null 2>&1 ||
  fail "piac --emit=goals failed"

PIA_BUILDER_KEY=$(cat "$work/builder.secret") "$solve" --signer="$id" \
  -o "$work/v" "$work/goals" || fail "signed pia-solve exited $?"
n=0
for v in "$work"/v/*.verdict; do
  n=$((n + 1))
  goal=$(basename "$v" .verdict)
  "$solve" --show "$v" >"$work/shown" || fail "--show cannot read $v"
  sed -n 2p "$work/shown" | grep -qx "goal $goal" ||
    fail "$v does not name its goal"
  [ "$(tail -1 "$work/shown")" = "signed-by $id" ] ||
    fail "$v is not signed by $id"
done
[ "$n" -gt 0 ] || fail "no verdicts"

st=0
env -u PIA_BUILDER_KEY "$solve" --signer="$id" -o "$work/nokey" "$work/goals" \
  2>/dev/null || st=$?
[ "$st" = 2 ] || fail "--signer without a key exited $st"
[ ! -e "$work/nokey" ] || [ -z "$(ls "$work/nokey")" ] ||
  fail "--signer without a key wrote verdicts"

st=0
PIA_BUILDER_KEY=$(cat "$work/other.secret") "$solve" --signer="$id" \
  -o "$work/wrong" "$work/goals" 2>/dev/null || st=$?
[ "$st" = 2 ] || fail "--signer with another key exited $st"

# Unsigned verdicts still name their goal and carry no seal. The seal of the
# others is the same size whatever it holds: its first 8 bytes, three
# lengths, the algorithm's 15 bytes, the key id and a 3,373-byte signature.
"$solve" -o "$work/plain" "$work/goals"
for v in "$work"/plain/*.verdict; do
  "$solve" --show "$v" >"$work/shown" || fail "--show cannot read $v"
  ! grep -q '^signed-by ' "$work/shown" || fail "$v is signed without --signer"
  plain=$(wc -c <"$v")
  sealed=$(wc -c <"$work/v/$(basename "$v")")
  [ $((sealed - plain)) = $((8 + 12 + 15 + 32 + 3373)) ] ||
    fail "the seal of $(basename "$v") is $((sealed - plain)) bytes"
done

# --show prints a goal file too, and refuses what is none of them.
"$solve" --show "$work"/goals/*.goal | head -1 >"$work/shown" || true
[ "$(cat "$work/shown")" = "pia-goal 1" ] || fail "--show of a goal file"
v=$(ls "$work"/v/*.verdict | head -1)
printf 'x' >>"$v"
! "$solve" --show "$v" >/dev/null 2>&1 || fail "--show took a changed verdict"
echo "ok: $n signed verdicts"
