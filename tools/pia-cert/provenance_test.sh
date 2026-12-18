#!/bin/sh
# pia-cert statement, sign, verify and dump on two modules, Blend importing
# Image.Pixels (ADR 0111 step 2): the statement chain, signatures in the
# object's section and in a detached .piasig, and each refusal.
set -eu
cert="$1" piac="$2" pixels="$3" blend="$4" secret="$5" public="$6"
dir="${TEST_TMPDIR:-$(mktemp -d)}/provenance"
rm -rf "$dir" && mkdir -p "$dir/iface"
fail() { echo "FAIL: $*"; exit 1; }
refuses() { # refuses <what> <command...>: the command must exit non-zero
  what="$1"; shift
  if "$@" >"$dir/out" 2>&1; then cat "$dir/out"; fail "$what"; fi
}
# sha256 <file>: its SHA-256 in hex. macOS has shasum, not sha256sum (#1554).
sha256() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -c1-64
  else shasum -a 256 "$1" | cut -c1-64; fi
}

"$piac" --emit=interface -o "$dir/iface" "$pixels" >/dev/null
"$piac" --emit=obj -o "$dir/pixels.o" "$pixels" >/dev/null
"$piac" --emit=obj --iface-path="$dir/iface" -o "$dir/blend.o" "$blend" >/dev/null
"$piac" --emit=obj --target=arm64-apple-macos -o "$dir/pixels-macho.o" \
  "$pixels" >/dev/null
st() { "$cert" statement --compiler="$piac" --builder=test "$@"; }

# Image.Pixels: statement, two signatures, verified; signing keeps the
# statement, on ELF and on Mach-O.
for o in pixels.o pixels-macho.o; do
  st --source="$pixels" -o "$dir/$o.st" "$dir/$o"
  grep -qx "module Image.Pixels" "$dir/$o.st" || fail "no module line"
  grep -q "^compiler piac .* $(sha256 "$piac")\$" "$dir/$o.st" \
    || fail "compiler line is not piac's measurement"
  refuses "signed without a statement" \
    "$cert" sign --key="$secret" --role=builder "$dir/$o"
  "$cert" sign --key="$secret" --role=builder --statement="$dir/$o.st" \
    "$dir/$o" >/dev/null
  "$cert" sign --key="$secret" --role=rebuilder "$dir/$o" >/dev/null
  refuses "signed twice in one role" \
    "$cert" sign --key="$secret" --role=builder "$dir/$o"
  refuses "signed in an unknown role" \
    "$cert" sign --key="$secret" --role=owner "$dir/$o"
  st --source="$pixels" "$dir/$o" | cmp -s - "$dir/$o.st" \
    || fail "signing changed $o's statement"
  "$cert" verify --key="$public" "$dir/$o" >"$dir/out"
  grep -qx "$dir/$o: verified" "$dir/out" || fail "$o did not verify"
  [ "$(grep -c ': good$' "$dir/out")" = 2 ] || fail "not two good signatures"
  "$cert" dump "$dir/$o" >"$dir/out"
  grep -q "^signature rebuilder mldsa65+ed25519 " "$dir/out" \
    || fail "dump shows no signatures"
done

# A key that did not sign verifies nothing.
"$cert" keygen "$dir/other.secret" "$dir/other.pub" >/dev/null
refuses "verified by a key that did not sign" \
  "$cert" verify --key="$dir/other.pub" "$dir/pixels.o"

# Blend was proved against Image.Pixels.Ops: its statement needs that
# module's statement, and then names it by hash.
refuses "a statement without its import" st --source="$blend" "$dir/blend.o"
grep -q "no statement given provides it" "$dir/out" || fail "wrong refusal"
st --source="$blend" --import="$dir/pixels.o" -o "$dir/blend.st" "$dir/blend.o"
grep -qx "import Image.Pixels $(sha256 "$dir/pixels.o.st")" \
  "$dir/blend.st" || fail "import line does not name Pixels' statement"
# The statement file and the signed object stand for the same import.
st --source="$blend" --import="$dir/pixels.o.st" "$dir/blend.o" \
  | cmp -s - "$dir/blend.st" || fail "import by file and by object differ"
refuses "Pixels' statement signed onto Blend" \
  "$cert" sign --key="$secret" --role=builder --statement="$dir/pixels.o.st" \
  "$dir/blend.o"

# An interface's signatures are detached, in <file>.piasig.
piai=$(ls "$dir"/iface/*Ops*.piai | head -n 1)
"$cert" sign --key="$secret" --role=producer --statement="$dir/pixels.o.st" \
  "$piai" >/dev/null
[ -f "$piai.piasig" ] || fail "no .piasig"
"$cert" verify --key="$public" "$piai" | grep -q ": verified$" \
  || fail "interface did not verify"
cp "$piai" "$dir/edited.piai" && cp "$piai.piasig" "$dir/edited.piai.piasig"
echo "(* edited *)" >>"$dir/edited.piai"
refuses "an edited interface verified" \
  "$cert" verify --key="$public" "$dir/edited.piai"
grep -q "not one the statement names" "$dir/out" || fail "wrong refusal"
# A changed signature byte (the last, in Ed25519's half) fails.
cp "$piai" "$dir/bad.piai"
size=$(wc -c <"$piai.piasig")
head -c $((size - 1)) "$piai.piasig" >"$dir/bad.piai.piasig"
tail -c 1 "$piai.piasig" | tr '\000-\377' '\001-\377\000' \
  >>"$dir/bad.piai.piasig"
refuses "a damaged signature verified" \
  "$cert" verify --key="$public" "$dir/bad.piai"
grep -q ": BAD$" "$dir/out" || fail "damaged signature not reported BAD"

# A changed certificate no longer matches the statement.
cp "$dir/pixels.o" "$dir/edited.o"
at=$(grep -obUa "module Image.Pixels" "$dir/edited.o" | head -n 1 | cut -d: -f1)
printf 'X' | dd of="$dir/edited.o" bs=1 seek="$at" conv=notrunc 2>/dev/null
refuses "an object with an edited certificate verified" \
  "$cert" verify --key="$public" "$dir/edited.o"
echo PASS
