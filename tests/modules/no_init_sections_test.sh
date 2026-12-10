#!/usr/bin/env bash
# The Pia objects of a program with module inits carry no initializer
# section the loader would run (ADR 0033, ADR 0024): no `__mod_init_func`
# in Mach-O and no `.init_array` or `.ctors` in ELF. The launch in `main`
# runs the inits instead, after the certificate check is possible.
status=0
for obj in "$@"; do
  for section in __mod_init_func __init_offsets .init_array .ctors; do
    if grep -q -a -F -- "$section" "$obj"; then
      echo "$obj has a $section section" >&2
      status=1
    fi
  done
done
exit $status
