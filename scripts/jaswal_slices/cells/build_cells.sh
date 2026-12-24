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
  G="python3 -I scripts/jaswal_slices/cells/gen_cellfex.py $DUMP $cid $f --mod $MP.${PC}_$cid --slice $SL --cells $MP.$PC --cellns $NS --tname $TN --stats $LOG/$cid.json"
  # precision tiers: default fields (fast fail at 8000 boxes), then wide fields, then (CORNERS=1 only) the
  # value bits of a near-tangent corner (B about 56, c37/C37_RESULT.md); tier 3 cells are DEFERred otherwise
  g0=$(date +%s); tier=1
  $G --max-boxes 8000 > "$LOG/$cid.gen" 2>&1 || { tier=2; $G --Br 44 --Bp 60 > "$LOG/$cid.gen" 2>&1; } || {
    if [ "${CORNERS:-0}" = 1 ]; then tier=3; $G --Br 64 --Bp 80 --depth 60 --max-boxes 150000 > "$LOG/$cid.gen" 2>&1 || { echo "$cid GENFAIL tier=3"; return; }
    else echo "$cid DEFER"; return; fi; }
  gs=$(( $(date +%s) - g0 ))
  s=$(date +%s)
  # memory: a cell whose root grid exceeds BIG coefficients (peak over 10 GB) builds alone (exclusive lock);
  # the others share the lock and run J at a time
  nn=$(python3 -I -c "import json,sys; s=json.load(open(sys.argv[1]))['shape']; print(s[0]*s[1]*s[2])" "$LOG/$cid.json")
  if [ "$nn" -gt "${BIG:-6000}" ] || [ $tier = 3 ]; then lk=-x; else lk=-s; fi
  # CPU of the build itself (user+sys of lake and lean), not wall time: lock waiting is not counted
  # at most SLOTS (default 3) cell builds at once in this container, whatever the number of drivers
  while :; do for k in $(seq 1 "${SLOTS:-3}"); do exec {fd}>/tmp/g4b_slot.$k; if flock -n $fd; then break 2; fi; exec {fd}>&-; done; sleep 5; done
  cpu=$( { TIMEFORMAT='%U %S'; time flock $lk /tmp/g4b_build.lock lake build "$MP.${PC}_$cid" > "$LOG/$cid.log" 2>&1; } 2>&1 )
  exec {fd}>&-
  rc=0; grep -q "Build completed successfully" "$LOG/$cid.log" || rc=1
  cpu=$(echo "$cpu" | awk '{printf "%d", $1+$2}')
  if [ $rc -eq 0 ] && ! grep -q "error" "$LOG/$cid.log"; then sha256sum "$f" | cut -c1-64 > "$LOG/$cid.ok"; st=PASS; else st=FAIL; fi
  echo "$cid $st rc=$rc secs=$(( $(date +%s) - s )) cpu=$cpu gen=$gs tier=$tier"
}
export -f one; export DUMP SL PC TN DP MP NS LOG
awk -F'\t' '$2=="OK"{print $1}' "$DUMP" | xargs -P "$J" -I{} bash -c 'one {}'
