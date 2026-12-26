#!/usr/bin/env bash
# What piac says of functions that implement a theory and rest on C (ADR
# 0102, sections 6 and 8): the trust report counts them as trusted, with
# the C behind each and the walks that tested it, and the certificate of
# the module built with that evidence records the same. A C stack that
# breaks the theory leaves no evidence, and evidence of another version of
# the file is refused.
set -euo pipefail
gather="$1" run="$2" broken="$3" piac="$4" cert="$5" src="$6" c="$7" evidence="$8"
shift 8
object=
while [ "$1" != "--" ]; do
  case "$1" in *foreign_stack.o) object="$1" ;; esac
  shift
done
shift
paths=()
for d in "$@"; do paths+=("--iface-path=$d"); done
tmp="$TEST_TMPDIR"
hash="$(cut -d' ' -f1 < <(sha256sum "$c" 2>/dev/null || shasum -a 256 "$c"))"
# The version and target differ by build and machine.
plain() { sed -E "s/piac [^ ]+ (on )?[^ ,]+/piac V \1T/; s/$hash/HASH/"; }

# After the run, what it says of each function that rests on C.
"$gather" "$run" "$piac" "$src" "$c" "$tmp/evidence" "$@" >"$tmp/out" 2>/dev/null
diff "$tmp/evidence" "$evidence"
diff - <(sed -n '/run cases/,$p' "$tmp/out" | plain) <<'EXPECTED'
1 run cases: 1 passed, 0 failed, 0 not decided
'c_new' implements 'Stack.empty': it held in 40 walks, seed 120098574296745962
'c_size' implements 'Stack.size': it held in 40 walks, seed 120098574296745962
'c_push' implements 'Stack.push': it held in 40 walks, seed 120098574296745962
'c_try' implements 'Stack.push': it held in 40 walks, seed 120098574296745962
'c_clear' implements 'Stack.clear': no walk tested it
tested by piac V on T, with foreign_stack.c (sha256 HASH); a test is evidence, not a proof
EXPECTED

# The trust report, with the evidence.
"$piac" --verify --no-lint --trust-report "--evidence=$evidence" \
  "${paths[@]}" "$src" >"$tmp/report"
diff - <(grep "refined by\|^  '\|^tested" "$tmp/report" | sed "s|$src:||" | plain) <<'EXPECTED'
34:56: the theory 'Stack.stack' is refined by 'cstack': 0 operations proved, 5 trusted
  'c_new' implements 'Stack.empty', resting on the foreign 'new_'; it held in 40 walks, seed 120098574296745962
  'c_size' implements 'Stack.size', resting on the 'assume 55:32', the foreign 'size_'; it held in 40 walks, seed 120098574296745962
  'c_push' implements 'Stack.push', resting on the foreign 'push_'; it held in 40 walks, seed 120098574296745962
  'c_try' implements 'Stack.push', resting on the foreign 'push_', the foreign 'size_'; it held in 40 walks, seed 120098574296745962
  'c_clear' implements 'Stack.clear', resting on the foreign 'clear_'; no walk tested it
tested by piac V on T, with foreign_stack.c (sha256 HASH); a test is evidence, not a proof
EXPECTED

# The certificate of the module that pia_library built.
diff - <("$cert" dump "$object" | grep "Stack\.\|^tested" | plain) <<'EXPECTED'
refines cstack Stack.stack Stack.empty by c_new (trusted)
refines cstack Stack.stack Stack.size by c_size (trusted)
refines cstack Stack.stack Stack.push by c_push (trusted)
refines cstack Stack.stack Stack.push by c_try (trusted)
refines cstack Stack.stack Stack.clear by c_clear (trusted)
tested c_new as Stack.empty in 40 walks, seed 120098574296745962
tested c_push as Stack.push in 40 walks, seed 120098574296745962
tested c_try as Stack.push in 40 walks, seed 120098574296745962
tested c_size as Stack.size in 40 walks, seed 120098574296745962
tested by piac V on T
tested with foreign_stack.c HASH
EXPECTED

# Each trusted item is listed once, though the theory's model holds a copy
# of every function to find counterexamples in.
[ "$(grep -c "trusted: the unsafe call" "$tmp/report")" = 6 ]
[ "$(grep -c "trusted: the 'assume'" "$tmp/report")" = 1 ]

# A stack that breaks the theory: the run fails and writes nothing.
if "$gather" "$broken" "$piac" "$src" "$c" "$tmp/none" "$@" >"$tmp/out" 2>/dev/null; then
  exit 1
fi
grep -q "the walk 'Stack_walk' does not hold" "$tmp/out"
[ ! -e "$tmp/none" ]

# Evidence of another version of the file.
{ cat "$src"; echo "let more (x : u8) : u8 = x"; } >"$tmp/foreign_stack.pia"
if "$piac" --verify --no-lint "--evidence=$evidence" "${paths[@]}" \
  "$tmp/foreign_stack.pia" >/dev/null 2>"$tmp/err"; then
  exit 1
fi
grep -q "is about another version of .*; test this one with 'piac --test --evidence=" "$tmp/err"

# --harness runs nothing, so there is nothing to write.
if "$piac" --test --no-lint "--evidence=$tmp/none" "--harness=$tmp/h.c" \
  "--test-object=$tmp/h.o" "${paths[@]}" "$src" >/dev/null 2>"$tmp/err"; then
  exit 1
fi
grep -q "\-\-evidence is what a run finds, and --harness runs nothing" "$tmp/err"
