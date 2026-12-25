#!/usr/bin/env bash
# Runs programs through the pia_binary `process_run`, which starts what its
# arguments name with Pia.Sys.Process and ends as that program did.
run="$PWD/$1"
cd "$TEST_TMPDIR" || exit 1
fail() {
  echo "$1" >&2
  exit 1
}
# check <exit status> <output> <arguments>...
check() {
  local want=$1 text=$2 got
  shift 2
  got=$("$run" "$@" 2>&1)
  local status=$?
  [ "$status" -eq "$want" ] || fail "'$*': exit status $status, expected $want"
  [ "$got" = "$text" ] || fail "'$*': printed '$got', expected '$text'"
}

# Arguments arrive whole, in order, empty ones and spaces too.
check 7 "3|a b||h\xc3\xff" sh -c 'printf "%s|%s|%s|%s" $# "$1" "$2" "$3"; exit 7' sh "a b" "" 'h\xc3\xff'
# The environment is this program's own.
PIA_GREETING="hello there" check 0 "hello there" sh -c 'printf %s "$PIA_GREETING"'
got=$(env -i PATH="$PATH" ONLY=1 "$run" env | grep -c '^ONLY=1$')
[ "$got" = 1 ] || fail "ONLY=1 did not reach env"
# A signal is not an exit status, and a path is not looked for in PATH.
check 137 "" sh -c 'kill -9 $$'
check 0 "" /bin/sh -c 'exit 0'
check 250 "" pia-no-such-program
# Output and errors go to the file, and nothing to this program's own.
check 3 "" - sh -c 'echo out; echo err >&2; exit 3'
[ "$(cat out.tmp)" = $'out\nerr' ] || fail "out.tmp holds '$(cat out.tmp)'"
# A program can start a program, and a long list of arguments fits.
check 9 "" "$run" sh -c 'exit 9'
many=()
for i in $(seq 1 20000); do many+=("argument-$i"); done
check 0 "20000 argument-20000" sh -c 'eval "last=\${$#}"; printf "%s %s" $# "$last"' sh "${many[@]}"
