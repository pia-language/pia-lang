#!/usr/bin/env bash
# Runs main_args_run with the arguments it checks, which exits 200 when it
# saw them all, and with none, when it exits 2; then main_unit_run, whose
# `unit` result is exit status 0.
check() {
  local want=$1
  shift
  "$@"
  local got=$?
  if [ "$got" -ne "$want" ]; then
    echo "$1: exit status $got, expected $want" >&2
    exit 1
  fi
}
check 200 "$1" tally "" $'h\xc3\xa9\xff'
check 2 "$1"
check 0 "$2"
check 0 "$2" ignored
