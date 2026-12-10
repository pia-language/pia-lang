#!/usr/bin/env bash
# Runs init_fail_run, whose module Fails has an @init that fails: the launch
# must exit with status 70 before `main`, saying which module failed and
# with what error (ADR 0033).
out=$("$1" 2>&1)
status=$?
if [ "$status" -ne 70 ]; then
  echo "exit status $status, expected 70; output: $out" >&2
  exit 1
fi
if [ "$out" != "pia: the init of module Fails failed: no_disk" ]; then
  echo "unexpected output: $out" >&2
  exit 1
fi
