#!/bin/bash
# every 50 min: save each in-progress piece's local per-cell dir ($WORK/runs/<piece>) to RUNS/<piece>/cells.tgz (checked
# by bundle.py), so a reclaimed container loses under an hour of per-cell stats; done.tsv already carries the pass list
RUNS=${RUNS:-/mnt/project-files/board-1215-sidework/BB7-T2f/g4/g4b_runs}; WORK=${WORK:-/home/user/work}
B=$(cd "$(dirname "$0")" && pwd)/bundle.py
while true; do
  for L in "$WORK"/runs/*/; do L=${L%/}; p=$(basename "$L"); R=$RUNS/$p
    [ -d "$R" ] && [ ! -f "$R/DONE" ] && python3 -I "$B" "$R/cells.tgz" "$L" > "$R/bundle.log" 2>&1
  done; sleep 3000
done
