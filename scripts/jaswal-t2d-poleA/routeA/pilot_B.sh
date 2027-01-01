#!/bin/bash
# pilot_B.sh WT DEP OUT [--plant] : route B's 10-cell pilot on the VM (or the PC), to measure what the records don't have.
#
# Cells (PILOT below; picked by machine from g4b_runsB done lists and bigcell/BIGCELL.tsv, see ROUTE_B_JOB.md):
#   S2430_T000_b0_k000: 6 ordinary cells (no t000 batch was ever timed) + 1 big cell (OOM in 15 GB, BIGCELL est 22,082 MB)
#   S2385_T001_b0_k110: 3 cells (t001 of S2385..S2440 was never timed)
# For each batch: cells_prep.sh (slice modules, table, dump: as run_piece2.sh), then each cell ALONE (J=1, ONLY=the cell +
# its host) under /usr/bin/time -v, so its CPU, wall and peak RSS are its own. Then the rebuild check of run_piece2's
# records: the regenerated cell module's sha256 must equal the sha in g4b_runsB/<batch>/done.tsv (the original build's).
# OUT/pilot.tsv: batch cid status cpu_s wall_s maxrss_mb src_sha same_as_done_list. Last line PILOT PASS/FAIL.
# --plant: one cell is compared against ANOTHER cell's done-list sha and must come out DIFF (the comparison is live).
# Restart: rerun; cells_prep skips what exists, a cell with a row in pilot.tsv is skipped. Each cell < 1 h (the big one
# is the only doubt: if it passes 1 h, that is the finding, and it goes to the big-cell path in the real run).
set -u
WT=$(realpath "$1"); DEP=$2; OUT=$(realpath -m "$3"); PL=${4:-}; HERE=$(cd "$(dirname "$0")" && pwd)
G4=${G4:-/mnt/project-files/board-1215-sidework/BB7-T2f/g4}
PILOT="S2430_T000_b0_k000:e0_c0,e134_c0,e135_c0,e14_c0,e17_c0,e18_c0,e103_c0 S2385_T001_b0_k110:e50_c0,e51_c0,e55_c0"
mkdir -p "$OUT"; T=$OUT/pilot.tsv; [ -s "$T" ] || printf 'batch\tcid\tstatus\tcpu_s\twall_s\tmaxrss_mb\tsrc_sha\tsame_as_done_list\n' > "$T"
export MEMBUDGET=${MEMBUDGET:-200000}
bad=0; first=1
for bc in $PILOT; do
  B=${bc%%:*}; TAG=PILOT; ( . "$HERE/cells_prep.sh"; echo ok ) > "$OUT/prep_$B.log" 2>&1 || true
  tail -1 "$OUT/prep_$B.log" | grep -qx ok || { echo "prep $B FAILED: $(tail -2 "$OUT/prep_$B.log")"; bad=$((bad+1)); continue; }
  TAG=PILOT; . "$HERE/cells_prep.sh" > /dev/null 2>&1
  python3 -I scripts/jaswal_slices/cells/share.py "$L/table.json" "$L/share" > /dev/null 2>&1
  for CID in $(echo "${bc#*:}" | tr , ' '); do
    grep -q "^$B	$CID	" "$T" && continue
    host=$(awk -F'\t' -v c=$CID '$1==c{print $2}' "$L/share/share.tsv"); h1=$(awk -F'\t' -v k="$host" '$2==k{print $1; exit}' "$L/share/share.tsv")
    { echo "$CID"; [ -n "$h1" ] && [ "$h1" != "$CID" ] && echo "$h1"; } > "$L/only.list"
    /usr/bin/time -v -o "$OUT/time_${B}_$CID.txt" env ONLY=$L/only.list scripts/jaswal_slices/cells/build_cells.sh "$D" "$SL" "$PC" "$TY" 1 "$L" > "$OUT/cells_${B}_$CID.out" 2>&1
    ln=$(grep "^$CID " "$OUT/cells_${B}_$CID.out" | tail -1); st=$(echo "$ln" | awk '{print $2}')
    cpu=$(awk -F': ' '/User time/{u=$2} /System time/{s=$2} END{printf "%.0f", u+s}' "$OUT/time_${B}_$CID.txt")
    wall=$(awk -F': ' '/Elapsed \(wall clock\)/{print $2}' "$OUT/time_${B}_$CID.txt")
    rss=$(awk -F': ' '/Maximum resident set size/{printf "%.0f", $2/1024}' "$OUT/time_${B}_$CID.txt")
    f=$DP/Cells/${PC}_$CID.lean; src=$( [ -f "$f" ] && sha256sum < "$f" | cut -c1-64 || echo none)
    want=$(awk -v c=$CID '$1==c{print $2}' "$G4/g4b_runsB/$B/done.tsv" | tail -1)
    if [ "$PL" = --plant ] && [ $first = 1 ]; then want=$(awk -v c=$CID '!/^#/ && $1!=c{print $2; exit}' "$G4/g4b_runsB/$B/done.tsv"); first=0; fi
    same=DIFF; [ -n "$want" ] && [ "$src" = "$want" ] && same=SAME
    [ -n "$want" ] || same=NO_RECORD
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$B" "$CID" "${st:-NONE}" "$cpu" "$wall" "$rss" "$src" "$same" >> "$T"
    { [ "$st" = PASS ] && [ $same = SAME ]; } || bad=$((bad+1))
  done
done
column -t -s$'\t' "$T"
awk -F'\t' 'NR>1 && $3=="PASS"{c+=$4; n++; if($6>m)m=$6} END{if(n) printf "cells PASS %d, CPU %d s (%.0f s/cell), max peak RSS %d MB\n", n, c, c/n, m}' "$T"
[ $bad = 0 ] && echo "PILOT PASS" || echo "PILOT FAIL ($bad cells not PASS+SAME)"; [ $bad = 0 ]
