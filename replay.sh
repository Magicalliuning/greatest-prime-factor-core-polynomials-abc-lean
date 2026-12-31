#!/usr/bin/env bash
# End-to-end replay script for M11 (Greatest Prime Factor, k-Free Core, Mahler S-Smooth, & Superelliptic Curves, Lean v4.36.0).
#
# Required environment variables:
#   LEAN_PATH    Must include pinned Mathlib and built lsernau/abc-lean (Theorems.Abc, Theorems.Vojta,
#                Theorems.Bridge.Radical, Theorems.Bridge.ProjectiveLine,
#                Theorems.Bridge.ProjectiveLineHeights, Lib.NumberField.Place.LogBound).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/m11-gpf-core-superelliptic-replay.XXXXXXXX")
printf 'Writing .olean outputs to %s\n' "$out"
mkdir -p "$out/M11"

: "${LEAN_PATH:?Set LEAN_PATH with pinned Mathlib and built lsernau/abc-lean}"
export LEAN_PATH="$out:$LEAN_PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version

check_mod() {
  local mod="$1"
  printf 'Checking M11/%s.lean\n' "$mod"
  (cd "$here" && lean -j"$LEAN_NUM_THREADS" -R "$here" -o "$out/M11/$mod.olean" "M11/$mod.lean")
}

for unit in Statement VojtaRadical GPFAndCore Audit; do
  check_mod "$unit"
done

printf 'Checking M11.lean\n'
(cd "$here" && lean -j"$LEAN_NUM_THREADS" -R "$here" -o "$out/M11.olean" "M11.lean")

printf '\nALL 4 M11 MODULES + ROOT + AXIOM AUDIT PASSED!\n'
