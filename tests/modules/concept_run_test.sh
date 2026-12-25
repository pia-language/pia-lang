#!/usr/bin/env bash
# Runs concept_run, whose exit status is its verdict: 0 when `main` bound
# the global of a static it reaches only through a concept (#1779).
exec "$1"
