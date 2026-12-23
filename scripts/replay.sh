#!/usr/bin/env bash
# Checks every module of the library again with the Lean kernel, after `lake build NLW`.
# Usage: scripts/replay.sh [NUMBER OF PROCESSES, default 4]
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
n=${1:-4}
d=$(mktemp -d) || exit 2
trap 'rm -rf "$d"' EXIT
sed -n 's/^public import //p' NLW.lean | sort > "$d/all"
awk -v n="$n" -v d="$d" '{ print > (d "/part." (NR % n)) }' "$d/all"
export LEAN_NUM_THREADS=1
for f in "$d"/part.*; do
  NLW_REPLAY_LIST="$f" lake env lean scripts/ReplayModules.lean > "$d/out.${f##*.}" 2>&1 &
done
wait
sed -n 's/^checked //p' "$d"/out.* | sort > "$d/checked"
if cmp -s "$d/all" "$d/checked"; then
  echo "All $(wc -l < "$d/all" | tr -d ' ') modules checked."
else
  echo "Only $(wc -l < "$d/checked" | tr -d ' ') of $(wc -l < "$d/all" | tr -d ' ') modules checked."
  grep -hv '^checked ' "$d"/out.* | head -n 20
  exit 1
fi
