#!/usr/bin/env bash
# Driver of the floored/bent cell-chart sweep (T2f G4b). Walks SWEEP_QUEUE.tsv in order; each batch is one piece.
# usage: sweep.sh OWNER J [FIRST LAST]   (OWNER names this container's driver, e.g. c1t2gg-a)
# Restart-proof: a batch is skipped when RUNS/<slice>_<piece>/DONE exists; it is claimed by
# RUNS/claims/<batch>.d/owner (atomic mkdir); a driver resumes its own claims after a restart and skips others'.
# Inside a batch, run_piece2.sh skips finished cells (.ok = sha256 of the checked module). A restart loses at
# most the cells in flight (minutes) plus the dump of the current piece (2-12 min, redone).
set -u
OWNER=$1; J=$2; FIRST=${3:-1}; LAST=${4:-999}
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
DEP=${DEP:-/tmp/dep/sphere-packing-dimension-4-data}
RUNS=${RUNS:-/mnt/project-files/board-1215-sidework/BB7-T2f/g4/g4b_runs}
# engine pin (12-25 freeze): refuse to run unless the tree's 13 engine files are ENGINE_B byte for byte; the
# combined hash goes into every piece's done list (run_piece2.sh) as its first line `#engine=<hash>`
EC=${ENGINE_CHECK:-/mnt/project-files/board-1215-sidework/JASWAL-FINISH/engine/check_engine.py}
eo=$(python3 -I "$EC" "$ROOT" 2>&1); set -- $eo
[ "${1:-}" = ENGINE_B_OK ] && [ -n "${2:-}" ] || { echo "ENGINE CHECK FAILED: $eo"; exit 3; }
export ENGINE_HASH=$2; echo "engine $ENGINE_HASH"
# preflight (12-25, after a fresh helper without python-flint failed 4 batches in 63 s): refuse to start without
# the generator's library or the deposit, and stop after FAILSTOP (3) failed batches in a row, so a broken setup
# cannot mark the queue failed batch after batch
python3 -c "import flint" 2>/dev/null || { echo "PREFLIGHT FAILED: python3 cannot import flint (pip install python-flint==0.9.0)"; exit 6; }
[ -d "$DEP/certificates" ] || { echo "PREFLIGHT FAILED: no deposit at DEP=$DEP"; exit 6; }
Q=$RUNS/SWEEP_QUEUE.tsv; mkdir -p "$RUNS/claims"; export CORNERS=${CORNERS:-1}
nf=0
grep -v '^#' "$Q" | while IFS=$'\t' read -r n rel sl ty br co nc fg; do
  [ "$nf" -ge "${FAILSTOP:-3}" ] && { echo "[$(date -u +%FT%TZ)] $OWNER: STOPPED after $nf failed batches in a row (check the setup)"; exit 7; }
  [ $((10#$n)) -lt $FIRST ] || [ $((10#$n)) -gt $LAST ] && continue
  # SLICES / NOT_SLICES: extended regexes on the slice name (e.g. one driver for the memory-heavy degree-16 slices)
  [ -n "${SLICES:-}" ] && ! echo "$sl" | grep -Eqx "$SLICES" && continue
  [ -n "${NOT_SLICES:-}" ] && echo "$sl" | grep -Eqx "$NOT_SLICES" && continue
  PC=$(echo "$ty" | tr t T)_b${br}_k$co
  [ -f "$RUNS/${sl}_$PC/DONE" ] && continue
  # a PARTIAL piece whose missing cells are all on the big-cell or corner list waits for those lists, not for a rerun
  scripts/jaswal_slices/cells/partial_settled.sh "$RUNS/${sl}_$PC" "$sl" "$PC" && continue
  # claim: atomic mkdir of claims/<batch>.d holding the OWNER; a plain claims/<batch> file is a claim by a driver
  # of the first version, honoured unless it says `reserved` (left for this version's drivers)
  c=$RUNS/claims/$n
  if [ -f "$c" ] && [ "$(cat "$c")" != reserved ]; then continue; fi
  if mkdir "$c.d" 2>/dev/null; then echo "$OWNER" > "$c.d/owner"
  elif [ "$(cat "$c.d/owner" 2>/dev/null)" != "$OWNER" ]; then continue; fi
  echo "[$(date -u +%FT%TZ)] batch $n $sl $PC ($nc cells) start"
  # a piece without cells has nothing to plant in: its slice's plants run on another piece (SWEEP_QUEUE full_gate)
  [ "$nc" = 0 ] && fg=0
  scripts/jaswal_slices/cells/prep_slice.sh "$DEP" "$rel" "$sl" || { echo "batch $n PREP FAILED"; echo "prep" > "$RUNS/claims/$n.failed"; nf=$((nf+1)); continue; }
  GATE_FULL=$fg scripts/jaswal_slices/cells/run_piece3.sh "$DEP" "$rel" "$sl" "$ty" "$br" "$co" "$J" "$RUNS"; prc=$?
  if [ $prc = 8 ]; then echo "[$(date -u +%FT%TZ)] batch $n SAVE FAILED: $OWNER stops (project folder full or refusing writes?)"
    date -u +%FT%TZ > "$RUNS/claims/$n.failed"; exit 8; fi
  if [ $prc = 5 ]; then echo "batch $n PARTIAL (corner cells deferred)"; date -u +%FT%TZ > "$RUNS/claims/$n.partial"
  elif [ $prc != 0 ]; then echo "batch $n FAILED"; date -u +%FT%TZ > "$RUNS/claims/$n.failed"; nf=$((nf+1)); fi
  [ $prc = 0 ] || [ $prc = 5 ] && nf=0
  echo "[$(date -u +%FT%TZ)] batch $n end"
done; r=$?; [ $r = 7 ] || [ $r = 8 ] && exit $r
echo "[$(date -u +%FT%TZ)] $OWNER: queue walked"
