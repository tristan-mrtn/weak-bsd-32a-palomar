#!/usr/bin/env bash
# Replays every declaration of the project in the Lean kernel with `leanchecker`. `lake build` and
# `#print axioms` do not catch a declaration added to the environment without the kernel check
# (for instance with `debug.skipKernelTC`); this does. Adapted from erdos-372.
# One module at a time: each run loads all of Mathlib, and parallel runs exhaust the memory.
# Run it from the repository root, after `lake build`.
set -euo pipefail
for module in $(ls WeakBSD32a/*.lean | sed 's/\.lean$//; s|/|.|g'); do
  lake env leanchecker "$module"
  echo "OK: $module"
done
echo "OK: every declaration replayed in the kernel."
