#!/usr/bin/env bash
# Generate and build every cell module of one piece's cell table, J at a time.
# usage: build_cells.sh DUMP SLICE PIECE TNAME J LOGDIR
# Restart-proof: LOGDIR (keep it in the project folder) gets CID.ok = sha256 of the module that checked
# with exit 0 and no `error` (built by `lake build`, so the dispatch module finds its .olean); a cell whose .ok matches its module is skipped. Each cell is one module of
# about a minute, so a restart loses at most the cells in flight.
set -u
DUMP=$1; SL=$2; PC=$3; TN=$4; J=$5; LOG=$6
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL.Cells
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL/Cells
NS=D4Packing.CasePairs.T2f.$SL.Cells.$PC
mkdir -p "$LOG"
one() {
  cid=$1; f=$DP/${PC}_$cid.lean
  if [ -f "$LOG/$cid.ok" ] && [ -f "$f" ] && [ -f ".lake/build/lib/lean/$DP/${PC}_$cid.olean" ] && [ "$(cat "$LOG/$cid.ok")" = "$(sha256sum "$f" | cut -c1-64)" ]; then
    echo "$cid SKIP"; return; fi
  python3 -I scripts/jaswal_slices/cells/gen_cellfex.py "$DUMP" "$cid" "$f" --mod "$MP.${PC}_$cid" --slice "$SL" \
    --cells "$MP.$PC" --cellns "$NS" --tname "$TN" --stats "$LOG/$cid.json" > "$LOG/$cid.gen" 2>&1 || { echo "$cid GENFAIL"; return; }
  s=$(date +%s)
  lake build "$MP.${PC}_$cid" > "$LOG/$cid.log" 2>&1; rc=$?
  if [ $rc -eq 0 ] && ! grep -q "error" "$LOG/$cid.log"; then sha256sum "$f" | cut -c1-64 > "$LOG/$cid.ok"; st=PASS; else st=FAIL; fi
  echo "$cid $st rc=$rc secs=$(( $(date +%s) - s ))"
}
export -f one; export DUMP SL PC TN DP MP NS LOG
awk -F'\t' '$2=="OK"{print $1}' "$DUMP" | xargs -P "$J" -I{} bash -c 'one {}'
