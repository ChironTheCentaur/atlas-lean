#!/usr/bin/env bash
# Drop big-cell rows of cells that passed in their own batch after all (12-27, batch 327: e181_c1 and e182_c0 were
# deferred, then built on the batch's retry with less memory pressure, so they are in its done.tsv): their rows leave
# BIGCELL.tsv (lock as defer_cells.sh) and the cloud lists (lock as bigcell_data.sh), and are kept in PRUNED.tsv.
# A cloud runner or the PC would otherwise build them again for nothing. The cell named by KEEP (the PC pack's planted
# cell, "slice piece cell") is never dropped.
# usage: bigcell_prune.sh            (env RUNS, BIGCELL_LIST, CLOUD_LIST[2|3], KEEP)
set -u
G4=/mnt/project-files/board-1215-sidework/BB7-T2f/g4; RUNS=${RUNS:-$G4/g4b_runsB}
BL=${BIGCELL_LIST:-$G4/bigcell/BIGCELL.tsv}; CL=${CLOUD_LIST:-$G4/bigcell/CLOUD.tsv}
CL2=${CLOUD_LIST2:-$G4/bigcell/CLOUD2.tsv}; CL3=${CLOUD_LIST3:-$G4/bigcell/CLOUD3.tsv}; CL4=${CLOUD_LIST4:-$G4/bigcell/CLOUD4.tsv}
PR=$(dirname "$BL")/PRUNED.tsv; X=$(mktemp); trap 'rm -f "$X"' EXIT
# the rows to drop: slice, piece, cell with a done.tsv row for the cell in RUNS/<slice>_<piece>/
awk -F'\t' 'NR>1 && $3!=""{print $1, $2, $3}' "$BL" | sort -u | while read -r SL PC C; do
  [ "$SL $PC $C" = "${KEEP:-none}" ] && continue
  awk -v c="$C" '$1==c{f=1} END{exit !f}' "$RUNS/${SL}_${PC}/done.tsv" 2>/dev/null && printf '%s\t%s\t%s\n' "$SL" "$PC" "$C"
done > "$X"
[ -s "$X" ] || { echo "pruned 0"; exit 0; }
drop() { awk -F'\t' 'NR==FNR{k[$1" "$2" "$3]=1; next} !(($1" "$2" "$3) in k)' "$X" "$1" > "$1.new" && mv "$1.new" "$1"; }
( flock 8; [ -s "$PR" ] || printf 'slice\tpiece\tcell\tstatus\tboxes_failing\tboxes\twhen\tdump\tpruned\n' > "$PR"
  awk -F'\t' -v t="$(date -u +%FT%TZ)" 'NR==FNR{k[$1" "$2" "$3]=1; next} FNR>1 && (($1" "$2" "$3) in k){print $0 "\t" t}' "$X" "$BL" >> "$PR"
  drop "$BL" ) 8> "$BL.lock"
( flock 8; for x in "$CL" "$CL2" "$CL3" "$CL4"; do [ -f "$x" ] && drop "$x"; done ) 8> "$CL.lock"
# read back: no dropped cell is left on any list
for x in "$BL" "$CL" "$CL2" "$CL3" "$CL4"; do [ -f "$x" ] || continue
  awk -F'\t' 'NR==FNR{k[$1" "$2" "$3]=1; next} (($1" "$2" "$3) in k){bad=1} END{exit bad}' "$X" "$x" || { echo "prune: rows left in $x"; exit 1; }; done
echo "pruned $(wc -l < "$X"): $(awk '{printf "%s %s %s; ", $1, $2, $3}' "$X")"
