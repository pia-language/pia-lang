#!/bin/sh
# piac --proofs (ADR 0115, decision 8). A piac that trusts the test
# builder's key proves a goal by a verdict that key sealed, without solving
# it; it solves every goal whose verdict is unsigned, signed by another key,
# for another goal or by another solver; and a piac that does not trust the
# key solves everything.
set -eu
piac=$1          # //tools/piac:piac_test_builders
plain_piac=$2    # //tools/piac:piac, which does not trust the test key
solve=$3
cert=$4
secret=$5        # security/builders/test/test-builder.secret
file=$6
compiled=$7      # a file that proves, for --emit=obj
generic=$8       # one whose generics are proved once, not per instance
guarded=$9       # a spec function whose goal holds only under its guard
work=${TEST_TMPDIR:-$(mktemp -d)}
fail() {
  echo "FAIL: $*"
  exit 1
}
stat() { # the value of verify-stats key $2 in file $1
  sed -n "s/.* $2=\([0-9]*\).*/\1/p" "$1"
}
id=$(sed -n 's/^id //p' "$(dirname "$secret")/test-builder.pub")
# --verify-stats tracks axioms, which is part of the goal, so the goals are
# emitted with the flags the --proofs runs below use.
# --emit=goals --signer also seals the module's manifest with the key; told
# to sign without it, piac fails.
if "$piac" --emit=goals --signer="$id" -o "$work/nokey" "$file" >/dev/null 2>&1; then
  fail "piac --emit=goals --signer ran without the key"
fi
PIA_BUILDER_KEY=$(cat "$secret") "$piac" --emit=goals --signer="$id" \
  --verify-stats -o "$work/goals" "$file" >/dev/null 2>&1 ||
  fail "piac --emit=goals failed"
ls "$work/goals" | grep -q '\.manifest$' || fail "no manifest"
goals=$(ls "$work/goals" | grep -c '\.goal$' || true)
[ "$goals" -gt 0 ] || fail "no goal files"
# What piac reports solving every goal itself: --proofs must not change it.
"$piac" --verify --verify-stats "$file" 2>/dev/null | grep -v '^verify-stats' |
  tail -1 >"$work/expected" || true

PIA_BUILDER_KEY=$(cat "$secret") "$solve" --signer="$id" -o "$work/signed" \
  "$work/goals" || fail "signing pia-solve exited $?"
# Only proofs are taken; a failed goal is solved again for its
# counterexample.
proved=$(cat "$work"/signed/*.verdict | grep -c '^result proved$' || true)
[ "$proved" -gt 0 ] || fail "no goal proved"
run() { # run <name> <piac> <proofs dir>
  "$2" --verify --verify-stats --proofs="$3" "$file" >"$work/$1.out" 2>&1 || true
  [ "$(grep -v '^verify-stats' "$work/$1.out" | tail -1)" = "$(cat "$work/expected")" ] ||
    fail "$1: piac --proofs reports $(tail -1 "$work/$1.out"), not $(cat "$work/expected")"
}
run signed "$piac" "$work/signed"
[ "$(stat "$work/signed.out" signed)" = "$proved" ] ||
  fail "$(stat "$work/signed.out" signed) of $proved proved goals taken from signed verdicts"

# Unsigned verdicts, or verdicts by a key piac does not trust, prove nothing.
"$solve" -o "$work/unsigned" "$work/goals"
"$cert" keygen "$work/other.secret" "$work/other.pub" >"$work/other.out"
other=$(sed -n 's/^key //p' "$work/other.out")
PIA_BUILDER_KEY=$(cat "$work/other.secret") "$solve" --signer="$other" \
  -o "$work/other" "$work/goals"
for dir in unsigned other; do
  run "$dir" "$piac" "$work/$dir"
  [ "$(stat "$work/$dir.out" signed)" = 0 ] || fail "took $dir verdicts"
done

# A sealed verdict moved to another goal's name is refused.
mkdir -p "$work/moved"
set -- "$work"/signed/*.verdict
if [ $# -ge 2 ]; then
  cp "$1" "$work/moved/$(basename "$2")"
  cp "$2" "$work/moved/$(basename "$1")"
  run moved "$piac" "$work/moved"
  [ "$(stat "$work/moved.out" signed)" = 0 ] || fail "took moved verdicts"
fi

# With the signed manifest, a goal with a signed proof is not even encoded:
# --dump-smt prints only the queries of the goals piac encoded.
encoded() { # encoded <name> <piac> <goals dir>
  "$2" --verify --verify-stats --dump-smt --goals="$3" --proofs="$work/signed" \
    "$file" >"$work/$1.dump" 2>&1 || true
  grep -c "^; $file" "$work/$1.dump" || true
}
all=$(encoded none "$piac" "$work/empty")
[ "$all" -gt "$proved" ] || fail "$all goals encoded without a manifest"
[ "$(encoded manifest "$piac" "$work/goals")" = $((all - proved)) ] ||
  fail "$(encoded manifest "$piac" "$work/goals") of $all goals encoded with the signed manifest, not $((all - proved))"
[ "$(grep -v '^verify-stats' "$work/manifest.dump" | grep -v '^;' | grep -v '^(' | tail -1)" = "$(cat "$work/expected")" ] ||
  fail "piac --goals reports $(tail -1 "$work/manifest.dump")"
# A manifest unsigned, signed by another key, or changed after it was
# signed is not read.
"$piac" --emit=goals --verify-stats -o "$work/unsigned-goals" "$file" >/dev/null 2>&1 || true
PIA_BUILDER_KEY=$(cat "$work/other.secret") "$piac" --emit=goals \
  --signer="$other" --verify-stats -o "$work/other-goals" "$file" >/dev/null 2>&1 || true
mkdir -p "$work/changed-goals"
for m in "$work"/goals/*.manifest; do
  sed 's/^goal \(.\)/goal 0\1/' "$m" >"$work/changed-goals/$(basename "$m")"
done
for dir in unsigned-goals other-goals changed-goals; do
  [ "$(encoded "$dir" "$piac" "$work/$dir")" = "$all" ] || fail "read the $dir manifest"
done
[ "$(encoded plain-goals "$plain_piac" "$work/goals")" = "$all" ] ||
  fail "piac read a manifest sealed by the test key"

# piac trusts only the builders' keys, so it ignores the test key's seals.
run plain "$plain_piac" "$work/signed"
[ "$(stat "$work/plain.out" signed)" = 0 ] || fail "piac trusted the test key"

# --emit=goals --as-obj lists the goals as --emit=obj does (probe arms,
# narrowed trust, and a generic's goals once, not again at each instance),
# so an object build reads its manifest and solves nothing.
as_obj() { # $1: name, $2: file
  PIA_BUILDER_KEY=$(cat "$secret") "$piac" --emit=goals --as-obj \
    --signer="$id" --verify-stats -o "$work/$1-goals" "$2" >/dev/null 2>&1 ||
    fail "$1: piac --emit=goals --as-obj failed"
  grep -q '^probe-arms 1$' "$work/$1-goals"/*.manifest &&
    grep -q '^narrow-trust 1$' "$work/$1-goals"/*.manifest ||
    fail "$1: the --as-obj manifest does not list goals as --emit=obj does"
  PIA_BUILDER_KEY=$(cat "$secret") "$solve" --signer="$id" \
    -o "$work/$1-signed" "$work/$1-goals" ||
    fail "$1: signing pia-solve exited $?"
  "$piac" --emit=obj -o "$work/$1.o" --verify-stats \
    --goals="$work/$1-goals" --proofs="$work/$1-signed" "$2" \
    >"$work/$1.out" 2>&1 || fail "$1: piac --emit=obj --goals failed"
  [ -s "$work/$1.o" ] || fail "$1: no object"
  [ "$(stat "$work/$1.out" solved)" = 0 ] ||
    fail "$1: the object build solved $(stat "$work/$1.out" solved) queries"
  [ "$(stat "$work/$1.out" signed)" -gt 0 ] ||
    fail "$1: no signed proofs taken"
}
as_obj compiled "$compiled"
as_obj generic "$generic"
# Every goal file is one the object build took: none is an instance's.
[ "$(ls "$work/generic-goals" | grep -c '\.goal$')" -le \
  "$(stat "$work/generic.out" signed)" ] ||
  fail "generic: $(ls "$work/generic-goals" | grep -c '\.goal$') goal files for $(stat "$work/generic.out" signed) signed proofs"
if "$piac" --as-obj --verify "$file" >/dev/null 2>&1; then
  fail "--as-obj without --emit=goals was accepted"
fi

# ADR 0115, amendment 1: the encode step also compiles the object, pending
# until --check-proofs finds a signed proof of every goal its manifest lists.
checked() { # $1: name, $2: file
  d="$work/$1-split"
  PIA_BUILDER_KEY=$(cat "$secret") "$piac" --emit=goals --as-obj \
    --signer="$id" --goals="$d/m" --obj="$d/pending.o" \
    --report="$d/pending.goals" -o "$d/g" "$2" \
    >/dev/null 2>&1 || fail "$1: piac --emit=goals --obj failed"
  "$cert" dump "$d/pending.o" | grep -q '^manifest pending ' ||
    fail "$1: the encoded object is not pending"
  if "$cert" check "$d/pending.o" >/dev/null 2>&1; then
    fail "$1: pia-cert check links a pending object"
  fi
  # No verdicts: every goal is unproved, and nothing is written.
  if "$piac" --check-proofs "$d/pending.o" --goals="$d/m" \
    --proofs="$work/none" -o "$d/none.o" >/dev/null 2>&1; then
    fail "$1: --check-proofs passed with no verdicts"
  fi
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
  [ "$(wc -c <"$d/pending.o")" = "$(wc -c <"$d/checked.o")" ] ||
    fail "$1: checking changed the object's size"
  # A tampered manifest is not found by its hash.
  for m in "$d"/m/*.manifest; do printf ' ' >>"$m"; done
  if "$piac" --check-proofs "$d/pending.o" --goals="$d/m" --proofs="$d/v" \
    -o "$d/tampered.o" >/dev/null 2>&1; then
    fail "$1: --check-proofs took a changed manifest"
  fi
}
checked compiled "$compiled"
checked generic "$generic"
checked guarded "$guarded"
if "$piac" --emit=goals --obj="$work/x.o" -o "$work/x" "$compiled" >/dev/null 2>&1; then
  fail "--obj without --as-obj was accepted"
fi
echo "ok: $proved of $goals goals from signed verdicts"
