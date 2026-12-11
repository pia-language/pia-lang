#!/usr/bin/env bash
# Runs tally_run, whose exit status is its verdict: 0 when Demo.Tally and
# its importer share one global per instance of box.n.
exec "$1"
