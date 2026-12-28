#!/usr/bin/env bash
# Runs hello, which is one line, and console_run: what each writes, and what
# each says and exits with when standard output cannot be written (#2238).
hello=$1
console=$2
err=$(mktemp)
trap 'rm -f "$err"' EXIT
failed=0

# expect <what> <got> <wanted>
expect() {
  if [ "$2" != "$3" ]; then
    echo "$1 was '$2', expected '$3'" >&2
    failed=1
  fi
}

# The `.` keeps the newline that `$(...)` would drop.
out=$("$hello" 2>"$err"; echo "$?.")
expect "hello" "$out" $'Hello, world!\n0.'
expect "hello's standard error" "$(cat "$err")" ""

"$hello" >&- 2>"$err"
expect "the status with no standard output" "$?" 1
expect "its standard error" "$(cat "$err")" "pia: main failed: BadFd"

if [ -c /dev/full ]; then # Linux has it
  "$hello" >/dev/full 2>"$err"
  expect "the status on a full disk" "$?" 1
  expect "its standard error" "$(cat "$err")" "pia: main failed: NoSpace"
fi

out=$("$console" three four 2>"$err"; echo "$?.")
expect "console_run" "$out" $'one\nthreefour7.'
expect "console_run's standard error" "$(cat "$err")" "two"

exit $failed
