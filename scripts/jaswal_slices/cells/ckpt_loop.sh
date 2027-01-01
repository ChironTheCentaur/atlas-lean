#!/usr/bin/env bash
# Every CKPT_EVERY s (default 1200): ckpt_cells.sh save for each piece this container is building (a local
# $WORK/runs/<piece> dir, no DONE in RUNS), then a clean pass over every batch of RUNS (all helpers):
#  - DONE batch: checkpoint dropped (run_piece3.sh drops it too);
#  - abandoned batch (no claim dir, newest checkpoint tar older than CKPT_STALE_H h, default 12): dropped.
#  A released batch keeps its checkpoint until then, so the driver that resumes it restores the built cells.
#  A failed or skipped save (ckpt_cells.sh exit status, 12-27) is an error line in the log and in $WORK/CKPT_ERRORS.
#  PARTIAL batches keep theirs (the piece module needs every cell when the deferred cells come back).
# Only directories ckpt_cells.sh wrote (marker file) are touched, and only the files it writes (ckpt_cells.sh drop).
# It only reads the build tree, so it can start or stop at any time without touching running cells. usage: ckpt_loop.sh
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); C=$ROOT/scripts/jaswal_slices/cells/ckpt_cells.sh
RUNS=${RUNS:?}; W=${WORK:-/home/user/work}
while :; do
  for L in "$W"/runs/S2*_T*; do [ -d "$L" ] || continue; p=$(basename "$L"); R=$RUNS/$p
    [ -d "$R" ] && [ ! -f "$R/DONE" ] || continue
    SL=${p%%_*}; PC=${p#*_}; bash "$C" save "$R" "$ROOT" "$SL" "$PC" >> "$W/ckpt_loop.log" 2>&1 ||
      { echo "$(date -u +%FT%TZ) ERROR: checkpoint save of $p failed or was skipped (see above)" | tee -a "$W/CKPT_ERRORS" >> "$W/ckpt_loop.log"; }; done
  for K in "$RUNS"/S2*_T*/ckpt; do [ -f "$K/.written_by_ckpt_cells" ] || continue; R=$(dirname "$K"); p=$(basename "$R")
    SL=${p%%_*}; PC=${p#*_}; TY=$(echo "${PC%%_*}" | tr T t); BR=${PC#*_b}; BR=${BR%%_*}; CO=${PC##*_k}
    n=$(awk -F'\t' -v s="$SL" -v t="$TY" -v b="$BR" -v c="$CO" '$3==s && $4==t && $5==b && $6==c {print $1}' "$RUNS/SWEEP_QUEUE.tsv")
    why=""; [ -f "$R/DONE" ] && why=DONE
    if [ -z "$why" ] && [ -n "$n" ] && [ ! -d "$RUNS/claims/$n.d" ]; then
      nt=$(ls -t "$K"/*.tgz 2>/dev/null | head -1); [ -n "$nt" ] && [ $(( $(date +%s) - $(stat -c %Y "$nt") )) -gt $(( ${CKPT_STALE_H:-12} * 3600 )) ] && why="abandoned (no claim, newest tar over ${CKPT_STALE_H:-12} h old)"; fi
    [ -n "$why" ] && { echo "$(date -u +%FT%TZ) $p: $why"; bash "$C" drop "$R" "$ROOT" "$SL" "$PC"; } >> "$W/ckpt_loop.log" 2>&1; done
  echo "$(date -u +%FT%TZ) live checkpoints $(du -cm "$RUNS"/*/ckpt/*.tgz 2>/dev/null | tail -1 | cut -f1) MB (cap ${CKPT_CAP_MB:-2048})" >> "$W/ckpt_loop.log"
  sleep "${CKPT_EVERY:-1200}"; done
