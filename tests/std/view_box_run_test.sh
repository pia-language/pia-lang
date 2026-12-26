#!/usr/bin/env bash
# Runs a pia_binary, `view_box_run`, `view_box_spill_run`,
# `view_box_lent_run` or `task_run`, whose exit status is its verdict.
exec "$1"
