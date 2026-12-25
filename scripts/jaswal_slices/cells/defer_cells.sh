#!/usr/bin/env bash
# Deferred cells of a piece (DEFER lines of cells.out) go to their list, one line per cell, kept once (flock):
#  generation failures -> GENFAIL_LIST (corner list, corner-k16/GENFAIL.tsv; "tier=3" = failed the corner rule)
#  killed for memory on every try ("tier=big") -> BIGCELL_LIST (bigcell/BIGCELL.tsv), for a machine with more memory
# Each line is read back after writing; exit 1 if any is missing. usage: defer_cells.sh CELLS_OUT SLICE PIECE
set -u
CO=$1; SL=$2; PC=$3
G4=/mnt/project-files/board-1215-sidework/BB7-T2f/g4
GL=${GENFAIL_LIST:-$G4/corner-k16/GENFAIL.tsv}; BL=${BIGCELL_LIST:-$G4/bigcell/BIGCELL.tsv}
bad=0
while read -r c _ fl bx tr; do
  if [ "${tr:-}" = tier=big ]; then L=$BL; st="OOM on every try in a ${CONTAINER_GB:-15} GB container (needs more memory)"
  else L=$GL; st="GENFAIL tiers 1-2 (tier 3 not tried)"; [ "${tr:-}" = tier=3 ] && st="GENFAIL tier 3 (corner rule: ${TIER3:---Br 64 --Bp 80 --wextra 32 --Cm 32 --depth 60 --max-boxes 150000})"; fi
  mkdir -p "$(dirname "$L")"; dd=dumps; [ "$L" = "$GL" ] || dd=$(dirname "$GL")/dumps   # corner list keeps its relative dumps/ path
  ( flock 8; [ -s "$L" ] || printf 'slice\tpiece\tcell\tstatus\tboxes_failing\tboxes\twhen\tdump\n' > "$L"
    grep -q "^$SL	$PC	$c	" "$L" || printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$SL" "$PC" "$c" "$st" "${fl#fail=}" "${bx#boxes=}" "$(date -u +%FT%TZ)" "$dd/${SL}_${PC}_$c.dump.tsv.gz" >> "$L" ) 8> "$L.lock"
  grep -q "^$SL	$PC	$c	" "$L" || { echo "defer: $c not in $L after writing"; bad=1; }
done < <(grep "^[^ ]* DEFER" "$CO")
exit $bad
