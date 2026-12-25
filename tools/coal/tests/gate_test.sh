#!/bin/sh
# coal's gate, proved in Pia, on the manifest and verdicts that piac and
# pia-solve signed: it opens with a signed proof of every goal, and stays
# shut when any one is missing, unsigned, forged, damaged, another goal's,
# or says that its goal failed.
set -eu
gate=$1 # gate_run
piac=$2
solve=$3
cert=$4
file=$5   # one that proves
failing=$6 # one with a goal that does not
work=${TEST_TMPDIR:-$(mktemp -d)}
fail() {
  echo "FAIL: $*"
  exit 1
}

# keygen <name>: a key pair; its id goes to <name>.id.
keygen() {
  "$cert" keygen "$work/$1.secret" "$work/$1.pub" >"$work/$1.out"
  sed -n 's/^key //p' "$work/$1.out" >"$work/$1.id"
}
# sign <key> <dir> <file>: the goals, manifest and verdicts of a file.
sign() {
  PIA_BUILDER_KEY=$(cat "$work/$1.secret") "$piac" --emit=goals \
    --signer="$(cat "$work/$1.id")" -o "$work/$2" "$3" >/dev/null 2>&1 ||
    fail "piac --emit=goals failed on $3"
  PIA_BUILDER_KEY=$(cat "$work/$1.secret") "$solve" \
    --signer="$(cat "$work/$1.id")" -o "$work/$2" "$work/$2" ||
    fail "pia-solve failed on $3"
}
keygen mine
keygen other
sign mine good "$file"
sign other foreign "$file"
sign mine failing "$failing"
"$solve" -o "$work/unsigned" "$work/good"

# frame <file>: the file after its length, as gate_run reads it.
frame() {
  size=$(wc -c <"$1")
  # shellcheck disable=SC2059 # the format is the bytes
  printf "$(printf '\\%03o\\%03o\\%03o\\%03o' $((size >> 24 & 255)) \
    $((size >> 16 & 255)) $((size >> 8 & 255)) $((size & 255)))"
  cat "$1"
}
# try <want> <what> <key> <manifest dir>: runs the gate with the verdicts
# of $work/v, by the order of the manifest's goals.
try() {
  {
    frame "$3"
    frame "$work/$4"/*.manifest
    "$solve" --show "$work/$4"/*.manifest | sed -n 's/^goal //p' |
      while read -r goal; do
        if [ -e "$work/v/$goal.verdict" ]; then
          frame "$work/v/$goal.verdict"
        else
          frame /dev/null
        fi
      done
  } >"$work/in"
  got=0
  "$gate" <"$work/in" || got=$?
  [ "$got" = "$1" ] || fail "$2: gate_run exited $got, not $1"
}
use() {
  rm -rf "$work/v"
  mkdir "$work/v"
  cp "$work/$1"/*.verdict "$work/v"
}

use good
try 0 "every goal has a signed proof" "$work/mine.pub" good
goals=$(ls "$work/v" | wc -l)
[ "$goals" -gt 2 ] || fail "only $goals verdicts"
first=$(ls "$work/v" | head -1)
last=$(ls "$work/v" | tail -1)

for v in "$work"/good/*.verdict; do
  rm "$work/v/$(basename "$v")"
  try 1 "$(basename "$v") is missing" "$work/mine.pub" good
  cp "$v" "$work/v"
done
cp "$work/unsigned/$first" "$work/v"
try 1 "an unsigned verdict" "$work/mine.pub" good
cp "$work/foreign/$first" "$work/v"
try 1 "a verdict another key signed" "$work/mine.pub" good
cp "$work/good/$last" "$work/v/$first"
try 1 "another goal's verdict" "$work/mine.pub" good
# The statement starts at byte 12, and the signature ends the file.
for at in 0 20 60 84 -1 -100 -3000; do
  size=$(wc -c <"$work/good/$first")
  [ "$at" -ge 0 ] || at=$((size + at))
  old=$(od -An -v -tu1 -j "$at" -N 1 "$work/good/$first" | tr -d ' ')
  {
    # macOS's head takes no count of 0.
    [ "$at" = 0 ] || head -c "$at" "$work/good/$first"
    # shellcheck disable=SC2059
    printf "$(printf '\\%03o' $((old ^ 1)))"
    tail -c +$((at + 2)) "$work/good/$first"
  } >"$work/v/$first"
  [ "$(wc -c <"$work/v/$first")" = "$size" ] || fail "damaging byte $at"
  try 1 "a verdict with byte $at changed" "$work/mine.pub" good
done

use good
try 0 "the same verdicts, whole again" "$work/mine.pub" good
try 3 "a manifest another key signed" "$work/mine.pub" foreign
try 3 "the manifest under another key" "$work/other.pub" good
sed 's/^id ./id x/' "$work/mine.pub" >"$work/bad.pub"
try 2 "a key file with a bad id" "$work/bad.pub" good
use failing
"$solve" --show "$work"/v/*.verdict | grep -q '^result failed$' ||
  fail "$failing proves"
try 1 "a goal that failed" "$work/mine.pub" failing
echo "ok: the gate opened for $goals signed proofs and for nothing less"
