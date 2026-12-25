#!/usr/bin/env bash
# Every CKPT_EVERY s (default 1200): ckpt_cells.sh save for each piece this container is building (a local
# $WORK/runs/<piece> dir, no DONE in RUNS). Run beside the drivers with setsid nohup, same RUNS/WORK; it only reads
# the build tree, so it can start or stop at any time without touching running cells. usage: ckpt_loop.sh
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); C=$ROOT/scripts/jaswal_slices/cells/ckpt_cells.sh
RUNS=${RUNS:?}; W=${WORK:-/home/user/work}
while :; do
  for L in "$W"/runs/S2*_T*; do [ -d "$L" ] || continue; p=$(basename "$L"); R=$RUNS/$p
    [ -d "$R" ] && [ ! -f "$R/DONE" ] || continue
    SL=${p%%_*}; PC=${p#*_}; bash "$C" save "$R" "$ROOT" "$SL" "$PC" >> "$W/ckpt_loop.log" 2>&1; done
  sleep "${CKPT_EVERY:-1200}"; done
