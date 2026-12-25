#!/bin/sh
# piac --check-proofs (ADR 0115, amendment 1). The encode step also compiles
# the object, pending until --check-proofs finds a signed proof of every goal
# its manifest lists, and so is the bitcode, which piac --link refuses until
# then (#1690); no verdicts, unsigned verdicts, a piac that does not
# trust the key or a changed manifest leave it pending. One test per file,
# apart from proofs_test.sh, so none runs near its time budget on macOS
# (#1523).
set -eu
piac=$1          # //tools/piac:piac_test_builders
plain_piac=$2    # //tools/piac:piac, which does not trust the test key
solve=$3
cert=$4
secret=$5        # security/builders/test/test-builder.secret
name=$6          # compiled, generic or guarded: the case BUILD.bazel names
file=$7          # a file that proves; for generic, one whose generics are
                 # proved once; for guarded, a spec goal held only under its
                 # guard
work=${TEST_TMPDIR:-$(mktemp -d)}
fail() {
  echo "FAIL: $*"
  exit 1
}
id=$(sed -n 's/^id //p' "$(dirname "$secret")/test-builder.pub")

checked() { # $1: name, $2: file
  d="$work/$1-split"
  PIA_BUILDER_KEY=$(cat "$secret") "$piac" --emit=goals --as-obj \
    --signer="$id" --goals="$d/m" --obj="$d/pending.o" \
    --bitcode="$d/pending.bc" --report="$d/pending.goals" -o "$d/g" "$2" \
    >/dev/null 2>&1 || fail "$1: piac --emit=goals --obj failed"
  "$cert" dump "$d/pending.o" | grep -q '^manifest pending ' ||
    fail "$1: the encoded object is not pending"
  if "$cert" check "$d/pending.o" >/dev/null 2>&1; then
    fail "$1: pia-cert check links a pending object"
  fi
  if "$piac" --link -o "$d/pending-linked.o" "$d/pending.bc" 2>"$d/err"; then
    fail "$1: piac --link took pending bitcode"
  fi
  grep -q 'compiled before its goals were proved' "$d/err" ||
    fail "$1: piac --link refused pending bitcode for another reason: $(cat "$d/err")"
  [ ! -e "$d/pending-linked.o" ] || fail "$1: piac --link wrote a pending object"
  # No verdicts: every goal is unproved, and nothing is written.
  if "$piac" --check-proofs "$d/pending.o" --goals="$d/m" \
    --proofs="$work/none" --bitcode-from="$d/pending.bc" \
    --bitcode="$d/none.bc" -o "$d/none.o" >/dev/null 2>&1; then
    fail "$1: --check-proofs passed with no verdicts"
  fi
  [ ! -e "$d/none.bc" ] || fail "$1: --check-proofs wrote unchecked bitcode"
  [ ! -e "$d/none.o" ] || fail "$1: --check-proofs wrote an unchecked object"
  # Unsigned verdicts prove nothing either.
  "$solve" -o "$d/unsigned" "$d/g"
  if "$piac" --check-proofs "$d/pending.o" --goals="$d/m" \
    --proofs="$d/unsigned" -o "$d/unsigned.o" >/dev/null 2>&1; then
    fail "$1: --check-proofs took unsigned verdicts"
  fi
  PIA_BUILDER_KEY=$(cat "$secret") "$solve" --signer="$id" -o "$d/v" "$d/g" ||
    fail "$1: signing pia-solve exited $?"
  # A piac that does not trust the key does not take them.
  if "$plain_piac" --check-proofs "$d/pending.o" --goals="$d/m" \
    --proofs="$d/v" -o "$d/plain.o" >/dev/null 2>&1; then
    fail "$1: a piac that does not trust the key checked the object"
  fi
  "$piac" --check-proofs "$d/pending.o" --goals="$d/m" --proofs="$d/v" \
    --report-from="$d/pending.goals" --report="$d/checked.goals" \
    --bitcode-from="$d/pending.bc" --bitcode="$d/checked.bc" \
    -o "$d/checked.o" || fail "$1: --check-proofs failed"
  # The released report names each goal's engine as --verify does (#1522).
  "$piac" --verify "$2" 2>/dev/null >"$d/verify.goals" || true
  sort "$d/verify.goals" >"$d/a"
  sort "$d/checked.goals" >"$d/b"
  cmp -s "$d/a" "$d/b" ||
    fail "$1: the checked report differs from --verify's: $(diff "$d/a" "$d/b" | head -5)"
  "$cert" dump "$d/checked.o" | grep -q '^manifest checked ' ||
    fail "$1: the checked object is not marked checked"
  "$cert" check "$d/checked.o" >/dev/null || fail "$1: pia-cert check refused it"
  # The checked bitcode links, and what it links to is checked too.
  "$piac" --link -o "$d/linked.o" "$d/checked.bc" ||
    fail "$1: piac --link refused checked bitcode"
  "$cert" dump "$d/linked.o" | grep -q '^manifest checked ' ||
    fail "$1: the linked object is not marked checked"
  "$cert" check "$d/linked.o" >/dev/null ||
    fail "$1: pia-cert check refused the linked object"
  # Bitcode that is not the pending object's is not marked.
  if "$piac" --check-proofs "$d/pending.o" --goals="$d/m" --proofs="$d/v" \
    --bitcode-from="$d/checked.bc" --bitcode="$d/other.bc" \
    -o "$d/other.o" >/dev/null 2>&1; then
    fail "$1: --check-proofs marked bitcode that is not pending"
  fi
  [ ! -e "$d/other.o" ] || fail "$1: --check-proofs wrote an object without its bitcode"
  [ "$(wc -c <"$d/pending.o")" = "$(wc -c <"$d/checked.o")" ] ||
    fail "$1: checking changed the object's size"
  # A tampered manifest is not found by its hash.
  for m in "$d"/m/*.manifest; do printf ' ' >>"$m"; done
  if "$piac" --check-proofs "$d/pending.o" --goals="$d/m" --proofs="$d/v" \
    -o "$d/tampered.o" >/dev/null 2>&1; then
    fail "$1: --check-proofs took a changed manifest"
  fi
}
checked "$name" "$file"
if [ "$name" = compiled ] &&
  "$piac" --emit=goals --obj="$work/x.o" -o "$work/x" "$file" >/dev/null 2>&1; then
  fail "--obj without --as-obj was accepted"
fi
echo "ok: --check-proofs checked $file"
