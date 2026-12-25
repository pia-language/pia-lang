#!/bin/sh
# Coal.Evidence, coal's proved reader of verdicts and manifests, against the
# compiler's own (`pia-solve --show`), on what piac and pia-solve write,
# sealed and not, and on the same files damaged. Both must take the same
# files, and read the same from them.
set -eu
reader=$1 # evidence_run
piac=$2
solve=$3
cert=$4
file=$5
work=${TEST_TMPDIR:-$(mktemp -d)}
fail() {
  echo "FAIL: $*"
  exit 1
}

"$cert" keygen "$work/secret" "$work/pub" >"$work/keygen.out"
id=$(sed -n 's/^key //p' "$work/keygen.out")
PIA_BUILDER_KEY=$(cat "$work/secret")
export PIA_BUILDER_KEY
mkdir "$work/files"
for kind in plain sealed; do
  signer=
  [ "$kind" = plain ] || signer="--signer=$id"
  # shellcheck disable=SC2086 # no signer is no argument
  "$piac" --emit=goals $signer -o "$work/$kind" "$file" >/dev/null 2>&1 ||
    fail "piac --emit=goals $signer failed"
  # shellcheck disable=SC2086
  "$solve" $signer -o "$work/$kind" "$work/$kind" ||
    fail "pia-solve $signer failed"
  for f in "$work/$kind"/*.verdict "$work/$kind"/*.manifest; do
    cp "$f" "$work/files/$kind-$(basename "$f")"
  done
done

# What the compiler's reader says of $1: the reader's exit status in `want`,
# and a manifest's goal files in $work/want.
expect() {
  : >"$work/want"
  want=3
  "$solve" --show "$1" >"$work/shown" 2>/dev/null || return 0
  case $(head -1 "$work/shown") in
  pia-verdict)
    want=1
    ! grep -q '^result proved$' "$work/shown" || want=0
    ;;
  pia-manifest)
    want=2
    sed -n 's/^goal //p' "$work/shown" >"$work/want"
    ;;
  esac
}
agree() {
  expect "$1"
  got=0
  "$reader" <"$1" >"$work/out" || got=$?
  [ "$got" = "$want" ] || fail "$2: Coal.Evidence says $got, the compiler $want"
  [ "$(od -An -v -tx1 "$work/out" | tr -d ' \n')" = "$(tr -d '\n' <"$work/want")" ] ||
    fail "$2: Coal.Evidence and the compiler read different goals"
}

n=0
for f in "$work"/files/*; do
  agree "$f" "$(basename "$f")"
  [ "$want" != 3 ] || fail "$(basename "$f") cannot be read"
  n=$((n + 1))
done
[ "$n" -gt 4 ] || fail "only $n files"

# One verdict and the manifest of each kind, cut, longer, and with single
# bytes changed: the same answer from both, whatever it is.
damaged=0
refused=0
damage() {
  agree "$work/bad" "$1"
  damaged=$((damaged + 1))
  [ "$want" != 3 ] || refused=$((refused + 1))
}
for f in $(ls "$work"/files/*.verdict | sed -n '1p;$p') "$work"/files/*.manifest; do
  name=$(basename "$f")
  size=$(wc -c <"$f")
  head -c $((size - 1)) "$f" >"$work/bad"
  damage "$name without its last byte"
  { cat "$f" && printf '\0'; } >"$work/bad"
  damage "$name with a byte more"
  for at in 0 6 7 8 11 12 40 72 73 76 77 80 84 88 89 90 100 105 110 115 120 130 140 150 160 170 180; do
    [ "$at" -lt "$size" ] || continue
    for byte in 000 001 002 377; do
      # macOS's head takes no count of 0.
      { { [ "$at" = 0 ] || head -c "$at" "$f"; } && printf "\\$byte" && tail -c +$((at + 2)) "$f"; } >"$work/bad"
      damage "$name with byte $at set to $byte"
    done
  done
done
[ "$refused" -gt 20 ] && [ "$refused" -lt "$damaged" ] ||
  fail "$refused of $damaged damaged files refused"
echo "ok: $n files, and $damaged damaged ones of which $refused are refused"
