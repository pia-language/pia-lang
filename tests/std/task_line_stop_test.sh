#!/usr/bin/env bash
# Runs `task_line_stop`: it ends well where the rules of a line are kept, and is
# stopped by `abort` (status 134) in each of the four ways to break them.
# A core file of the stacks' address space takes seconds to write, four times.
ulimit -c 0
"$1" || { echo "stopped, or found a task, where the rules are kept: $?"; exit 1; }
for args in "a" "a b" "a b c" "a b c d"; do
  # shellcheck disable=SC2086
  "$1" $args
  status=$?
  if [ "$status" -ne 134 ]; then
    echo "with '$args' the program ended with $status, not by abort"
    exit 1
  fi
done
