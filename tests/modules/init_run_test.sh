#!/usr/bin/env bash
# Runs init_run: it exits 0 when `main` saw that Zulu's, Mid's and Alpha's
# inits ran in that order, and the launch then drops their state in
# reverse, each drop printing its module's initial (ADR 0033).
out=$("$1")
status=$?
if [ "$status" -ne 0 ]; then
  echo "exit status $status, expected 0" >&2
  exit 1
fi
if [ "$out" != "$(printf 'A\nM\nZ')" ]; then
  echo "drops printed '$out', expected A, M, Z on their own lines" >&2
  exit 1
fi
