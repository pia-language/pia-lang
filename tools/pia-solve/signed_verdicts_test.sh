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
  sed -n 2p "$v" | grep -qx "goal $goal" || fail "$v does not name its goal"
  [ "$(tail -2 "$v" | head -1)" = "signed-by $id" ] ||
    fail "$v is not signed by $id"
  # Count the hex digits instead of a 6746-fold repeat: BSD grep on macOS
  # rejects repeat counts over RE_DUP_MAX (255).
  sig=$(tail -1 "$v")
  hex=${sig#signature }
  [ "$hex" != "$sig" ] && [ ${#hex} -eq 6746 ] &&
    ! printf '%s' "$hex" | grep -q '[^0-9a-f]' ||
    fail "$v has no 3,373-byte signature"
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

# Unsigned verdicts still name their goal and carry no seal.
"$solve" -o "$work/plain" "$work/goals"
for v in "$work"/plain/*.verdict; do
  ! grep -q '^signed-by ' "$v" || fail "$v is signed without --signer"
done
echo "ok: $n signed verdicts"
