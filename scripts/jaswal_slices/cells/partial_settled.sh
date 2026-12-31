#!/usr/bin/env bash
# Exit 0 when a PARTIAL piece has nothing left to do in a container: every cell of its cells.list that is not in its
# done.tsv is already on the big-cell list or the corner list (same slice, piece, cell). Then re-running it would only
# redo the dump and defer the same cells (helper 1, batch 008: a 40-minute dump for the same 13 cells).
# usage: partial_settled.sh R SLICE PIECE
set -u
R=$1; SL=$2; PC=$3; G4=/mnt/project-files/board-1215-sidework/BB7-T2f/g4
BL=${BIGCELL_LIST:-$G4/bigcell/BIGCELL.tsv}; GL=${GENFAIL_LIST:-$G4/corner-k16/GENFAIL.tsv}
[ -f "$R/PARTIAL" ] && [ -s "$R/cells.list" ] && [ -f "$R/done.tsv" ] || exit 1
m=$(awk 'NR==FNR{if($1 !~ /^#/) d[$1]=1; next} !($1 in d)' "$R/done.tsv" "$R/cells.list")
[ -n "$m" ] || exit 1      # nothing missing: not a PARTIAL to skip (the gate and piece still have to run)
l=$(cat "$BL" "$GL" 2>/dev/null | awk -F'\t' -v s="$SL" -v p="$PC" '$1==s && $2==p {print $3}' | sort -u)
[ -z "$(comm -23 <(echo "$m" | sort -u) <(echo "$l"))" ]
