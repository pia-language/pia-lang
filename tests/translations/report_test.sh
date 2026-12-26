#!/usr/bin/env bash
# A translation that gives another value than Z3 fails the comparison and is
# named, and so does a run that compared too little (ADR 0102, section 7).
set -euo pipefail
compare="$1"
cd "$TEST_TMPDIR"

cat >made.json <<'EOF'
{"file": "a.pia", "total": 3, "wrong": [], "left_out": {}, "cases": [
 {"function": "f", "call": "(f 1)", "value": "2", "lean": true},
 {"function": "g", "call": "(g 1)", "value": "3", "lean": false}]}
EOF
printf '1 pass 0 0 agree_probe example 0\n2 pass 0 0 agree_probe example 1\n' >ran
echo '"agree 0 true"' >said

# Runs the report, which has to exit $1 and say $2.
report() {
  local status=0
  "$OLDPWD/$compare" report --out=made --ran="$3" --lean-said="$4" \
    --at-least="$5" >out || status=$?
  if [[ $status != "$1" ]] || ! grep -qF -- "$2" out; then
    echo "expected exit $1 and '$2', got exit $status:"
    cat out
    exit 1
  fi
}

report 0 "2 of 3 spec functions compared, in 2 calls, and 1 of them in Lean" \
  ran said 2
report 1 "error: --at-least=3 functions were to be compared" ran said 3

sed 's/^2 pass/2 fail/' ran >ran_wrong
report 1 "disagree: (g 1): Z3 says 3, and the compiled function another value" \
  ran_wrong said 2
sed 's/true/false/' said >said_wrong
report 1 "disagree: (f 1): Z3 says 2, and Lean another value" ran said_wrong 2

sed -i.old 's/"wrong": \[\]/"wrong": [["(h 1)", "Z3 proves that it has no value"]]/' \
  made.json
report 1 "disagree: (h 1): Z3 proves that it has no value" ran said 2
