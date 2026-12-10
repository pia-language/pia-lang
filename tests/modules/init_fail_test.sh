#!/usr/bin/env bash
# Runs init_fail_run, whose module Fails has an @init that fails after
# Zulu's, Mid's and Alpha's inits ran: the launch must drop their state in
# reverse order (each drop prints its module's initial), say which module
# failed and with what error, and exit with status 70 before `main`
# (ADR 0033).
err=$(mktemp)
out=$("$1" 2>"$err")
status=$?
if [ "$status" -ne 70 ]; then
  echo "exit status $status, expected 70" >&2
  exit 1
fi
if [ "$(cat "$err")" != "pia: the init of module Fails failed: no_disk" ]; then
  echo "unexpected standard error: $(cat "$err")" >&2
  exit 1
fi
if [ "$out" != "$(printf 'A\nM\nZ')" ]; then
  echo "drops printed '$out', expected A, M, Z on their own lines" >&2
  exit 1
fi
