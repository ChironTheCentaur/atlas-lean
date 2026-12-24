#!/usr/bin/env bash
# One floored/bent triple piece end to end, sweep version (T2f G4b): run_piece2.sh, then a gate (full with
# plants when GATE_FULL=1, else bound + build + axioms), a DONE summary, and cleanup of the local cell files.
# usage: run_piece3.sh DEPOSIT SLICE_REL SLICE TYPE BRANCH COMBO J RUNS
# Restart-proof: run_piece2.sh skips finished steps and cells (.ok bound to the module sha); DONE marks the piece.
set -u
DEP=$1; REL=$2; SL=$3; TY=$4; BR=$5; CO=$6; J=$7; RUNS=$8
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
TU=$(echo "$TY" | tr t T); PC=${TU}_b${BR}_k${CO}; R=$RUNS/${SL}_$PC
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL
[ -f "$R/DONE" ] && { echo "$SL $PC already DONE"; exit 0; }
t0=$(date +%s)
scripts/jaswal_slices/cells/run_piece2.sh "$DEP" "$REL" "$SL" "$TY" "$BR" "$CO" "$J" "$RUNS"; rc=$?
v=$(grep "^VERDICT" "$R/GATE.md" 2>/dev/null | tail -1)
n=$(grep -c " PASS \| SKIP" "$R/cells.out" 2>/dev/null); nf=$(grep -vc " PASS \| SKIP" "$R/cells.out" 2>/dev/null)
cpu=$(cat "$R/cells.prev" "$R/cells.out" 2>/dev/null | grep -o "cpu=[0-9]*" | cut -d= -f2 | paste -sd+ | bc 2>/dev/null)
gen=$(cat "$R/cells.prev" "$R/cells.out" 2>/dev/null | grep -o "gen=[0-9]*" | cut -d= -f2 | paste -sd+ | bc 2>/dev/null)
if [ $rc -eq 0 ] && echo "$v" | grep -q "PASS"; then
  # the committed modules also go to the project folder, so a reclaimed container loses nothing
  cp "$DP/Cells/$PC.lean" "$R/table.lean"; cp "$DP/Pieces/$PC.lean" "$R/piece.lean"
  # the per-cell files of the piece (local, see run_piece2.sh) go to the project folder as one checked tar
  L=${WORK:-/home/user/work}/runs/${SL}_$PC
  if [ -d "$L" ]; then python3 -I scripts/jaswal_slices/cells/bundle.py "$R/cells.tgz" "$L" > "$R/bundle.log" 2>&1 || {
    echo "$SL $PC NOT DONE: bundle check failed"; exit 1; }; fi
  printf 'slice %s piece %s cells_pass %s cpu_s %s gen_s %s wall_s %s %s\n' "$SL" "$PC" "$n" "${cpu:-0}" "${gen:-0}" "$(( $(date +%s) - t0 ))" "$v" > "$R/DONE"
  # keep the table and piece modules (committed) and the sha manifest (R/done.tsv, and the .ok files in R/cells.tgz); cell modules regenerate
  # byte for byte from the dump, so the local copies and build outputs go
  rm -f "$DP"/Cells/${PC}_e*.lean .lake/build/lib/lean/$DP/Cells/${PC}_e*.* .lake/build/ir/$DP/Cells/${PC}_e*.* 2>/dev/null
  rm -f "${WORK:-/home/user/work}/cells/${SL}_$PC.tsv"
  [ -d "$L" ] && rm -rf "$L"
  cat "$R/DONE"
else
  echo "$SL $PC NOT DONE rc=$rc failing_cells=$nf $v"; exit 1
fi
