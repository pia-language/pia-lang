#!/bin/sh
# Fails when //src/verify:solve depends on a part of the front end
# (ADR 0115, decision 2). $1 is the genquery's list of its dependencies.
set -eu
bad=$(grep -E '^//src/(syntax|sema|irgen|dialect|transforms|meta|codegen|comptime|gpu|repl|lsp|cert|migrate|runtime)[:/]|^//src/verify:verify$|^//tools/piac' "$1" || true)
if [ -n "$bad" ]; then
  echo "//src/verify:solve depends on the front end:"
  echo "$bad"
  exit 1
fi
echo "ok: //src/verify:solve depends on no part of the front end"
