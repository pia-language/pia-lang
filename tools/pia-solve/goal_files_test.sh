#!/bin/sh
# Goal files and verdicts (ADR 0115, step 3). For each Pia file:
#  - `piac --emit=goals` writes the same goal files on 1 thread and on 4,
#    each packed and named by the SHA-256 of its bytes;
#  - `pia-solve` and `piac --solve` write byte-identical verdicts for them,
#    one per goal file;
#  - when `piac --verify` proves the file, every verdict is "proved", and
#    when it does not, some verdict is not.
set -eu
piac=$1
solve=$2
shift 2
work=${TEST_TMPDIR:-$(mktemp -d)}
sum() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | cut -d' ' -f1
  else
    shasum -a 256 "$1" | cut -d' ' -f1
  fi
}
fail() {
  echo "FAIL: $*"
  exit 1
}
for file in "$@"; do
  name=$(basename "$file" .pia)
  dir=$work/$name
  mkdir -p "$dir"
  proved=0
  "$piac" --verify "$file" >"$dir/verify.out" 2>&1 || proved=$?
  "$piac" --emit=goals --jobs=1 -o "$dir/g1" "$file" >"$dir/g1.out" 2>&1 ||
    fail "$name: piac --emit=goals --jobs=1 exited $?: $(cat "$dir/g1.out")"
  "$piac" --emit=goals --jobs=4 -o "$dir/g4" "$file" >"$dir/g4.out" 2>&1 ||
    fail "$name: piac --emit=goals --jobs=4 exited $?"
  diff -r "$dir/g1" "$dir/g4" >/dev/null ||
    fail "$name: the goal files differ between --jobs=1 and --jobs=4"
  goals=0
  for g in "$dir"/g1/*.goal; do
    [ -e "$g" ] || continue
    goals=$((goals + 1))
    [ "$(sum "$g")" = "$(basename "$g" .goal)" ] ||
      fail "$name: $(basename "$g") is not named by its SHA-256"
    # Stored packed (#1318); --show gives the text back.
    head -c 16 "$g" | grep -q '^pia-goal-zstd 1 ' ||
      fail "$name: $(basename "$g") is not packed"
    "$solve" --show "$g" | head -1 | grep -qx 'pia-goal 1' ||
      fail "$name: pia-solve --show $(basename "$g") gave no goal text"
  done
  [ "$goals" -gt 0 ] || fail "$name: no goal files"
  s1=0
  "$solve" --jobs=4 -o "$dir/v1" "$dir/g1" || s1=$?
  s2=0
  "$piac" --solve --jobs=1 -o "$dir/v2" "$dir/g1" || s2=$?
  [ "$s1" -le 1 ] || fail "$name: pia-solve exited $s1"
  [ "$s1" = "$s2" ] || fail "$name: pia-solve exited $s1, piac --solve $s2"
  diff -r "$dir/v1" "$dir/v2" >/dev/null ||
    fail "$name: pia-solve and piac --solve wrote different verdicts"
  verdicts=$(ls "$dir/v1" | grep -c '\.verdict$' || true)
  [ "$verdicts" = "$goals" ] ||
    fail "$name: $verdicts verdicts for $goals goal files"
  unproved=$("$solve" --show "$dir"/v1/*.verdict | grep -c '^result failed$' || true)
  if [ "$proved" = 0 ] && [ "$unproved" != 0 ]; then
    fail "$name: piac --verify proves it, but $unproved verdicts fail"
  fi
  if [ "$proved" != 0 ] && [ "$unproved" = 0 ]; then
    fail "$name: piac --verify fails it, but every verdict is proved"
  fi
  # A goal the wall clock stops has no verdict, and the run fails.
  st=0
  "$solve" --solver-timeout=1 -o "$dir/vt" "$dir/g1" 2>/dev/null || st=$?
  timed=$(ls "$dir/vt" | grep -c '\.verdict$' || true)
  if [ "$st" = 1 ]; then
    [ "$timed" -lt "$goals" ] || fail "$name: a timed-out run wrote every verdict"
  else
    [ "$st" = 0 ] && [ "$timed" = "$goals" ] ||
      fail "$name: pia-solve --solver-timeout=1 exited $st with $timed verdicts"
  fi
  echo "ok: $name: $goals goal files, $unproved not proved"
done
