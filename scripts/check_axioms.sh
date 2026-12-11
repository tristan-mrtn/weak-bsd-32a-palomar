#!/usr/bin/env bash
# Prints the axioms of the finished theorems (Verify.lean, which also checks that the main
# statement has not changed) and fails if Verify.lean does not compile, or if one of them depends
# on `sorryAx` or on an axiom other than propext, Classical.choice, Quot.sound.
# Adapted from erdos-372. Run it from the repository root, after `lake build`.
set -uo pipefail

# One "<name> depends on axioms: [...]" record per line: `#print axioms` wraps long lists.
records() { tr '\n' ' ' | grep -o "'[^']*' \(depends on axioms: \[[^]]*\]\|does not depend on any axioms\)"; }

if ! output=$(lake env lean Verify.lean 2>&1); then
  echo "$output"
  echo "FAILURE: Verify.lean does not compile (has the main statement changed?)." >&2
  exit 1
fi
finished=$(echo "$output" | records)
echo "$finished"
if [ -z "$finished" ]; then
  echo "FAILURE: no axiom report found in the output of Verify.lean." >&2
  exit 1
fi
if echo "$finished" | grep -q "sorryAx"; then
  echo "FAILURE: a finished theorem uses sorry." >&2
  exit 1
fi
others=$(echo "$finished" | grep -o '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' \
  | grep -v -E '^(propext|Classical\.choice|Quot\.sound)?$' || true)
if [ -n "$others" ]; then
  echo "FAILURE: non-standard axioms: $others" >&2
  exit 1
fi
echo "OK: finished theorems use the standard axioms only, and the main statement is unchanged."
