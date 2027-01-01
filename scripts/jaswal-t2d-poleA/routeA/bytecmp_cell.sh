#!/bin/bash
# bytecmp_cell.sh WT TARDIR BATCH CID DEP [--plant] : route A's import-byte confirmation for ONE small cell.
#
#   WT      a scratch worktree of atlas-lean at 6c831b3 whose Lake build has the engine (c2624pc's tree is fine if it may
#           receive generated files under Slices/<S>/{Tab,CellTab,Cells}; a fresh `git worktree add` is cleaner)
#   TARDIR  the batch tar unpacked (MANIFEST, SOURCES.sha256, OLEAN.SHA256SUMS, the .olean files)
#   BATCH   <S>_T<t>_b<b>_k<k>;  CID  e<n>_c<m> (pick_bytecmp.py picks the smallest cell per kit)
#   DEP     the deposit root (sphere-packing-dimension-4-data, release asset 888041498)
# Regenerates the batch's per-slice modules and its cell table and the one cell with the kit's own scripts at 6c831b3
# (prep_slice.sh, gen_cells.py, DumpCells.lean, build_cells.sh ONLY=<cell + its host>; the generators are the same blobs
# at every kit, MISSING_ROWS 4C), Lake-builds them, then compares:
#   source: sha256 of every regenerated .lean that SOURCES.sha256 lists (Tab, CellTab, the table, the cell) = the list
#   olean:  sha256 of .olean, .olean.server, .olean.private of those modules = OLEAN.SHA256SUMS
# and times `leanchecker` on the cell module (the kernel replay of its own declarations, for the price of a kernel-only
# re-check). Prints BYTECMP SAME / BYTECMP DIFF <files>; exit 0 only on SAME. --plant compares the cell's olean with a
# DIFFERENT cell's OLEAN.SHA256SUMS line and must print BYTECMP DIFF (the comparison is live).
# Cost: Data + Tab + CellTab builds (minutes), the dump (~2 min), one cell (~1 min). Restart: rerun; every step skips
# outputs that exist (the kit's own rule), the comparison is redone.
# UNTESTED in the cloud container (needs the Lake-built tree); written to the kit's scripts at 6c831b3.
set -u
WT=$(realpath "$1"); TD=$(realpath "$2"); B=$3; CID=$4; DEP=$5; PL=${6:-}; HERE=$(cd "$(dirname "$0")" && pwd)
[ "$(awk '$1=="batch"{print $2}' $TD/MANIFEST)" = "$B" ] || { echo "BYTECMP FAIL: MANIFEST batch is not $B"; exit 1; }
TAG=BYTECMP; . "$HERE/cells_prep.sh"
# the cell and, if it is a thin wrapper of a host cell (share.py), its host
python3 -I scripts/jaswal_slices/cells/share.py "$L/table.json" "$L/share" > /dev/null 2>&1
host=$(awk -F'\t' -v c=$CID '$1==c{print $2}' "$L/share/share.tsv" 2>/dev/null); h1=$(awk -F'\t' -v k="$host" '$2==k{print $1; exit}' "$L/share/share.tsv" 2>/dev/null)
{ echo "$CID"; [ -n "$h1" ] && [ "$h1" != "$CID" ] && echo "$h1"; } > "$L/only.list"
echo "[$(date -u +%T)] cell $CID (host ${h1:-itself})"
ONLY=$L/only.list scripts/jaswal_slices/cells/build_cells.sh "$D" "$SL" "$PC" "$TY" 2 "$L" > "$R/cells.out" 2>&1
grep -q "^$CID PASS" "$R/cells.out" || { echo "BYTECMP FAIL: cell build: $(grep "^$CID" "$R/cells.out" | head -1)"; exit 1; }
# compare
diff=0; n=0
for m in Tab CellTab Cells/$PC Cells/${PC}_$CID; do
  f=$DP/$m.lean; want=$(grep "  $f\$" $TD/SOURCES.sha256 | cut -c1-64)
  if [ -n "$want" ]; then n=$((n+1)); got=$(sha256sum < "$f" | cut -c1-64); [ "$got" = "$want" ] || { echo "DIFF source $f"; diff=$((diff+1)); }; fi
  for x in olean olean.server olean.private; do o=$DP/$m.$x; want=$(grep "  $o\$" $TD/OLEAN.SHA256SUMS | cut -c1-64)
    if [ "$PL" = --plant ] && [ "$m" = "Cells/${PC}_$CID" ]; then
      want=$(grep "  $DP/Cells/${PC}_e[0-9]*_c[0-9]*\.$x\$" $TD/OLEAN.SHA256SUMS | grep -v "_${CID}\.$x\$" | head -1 | cut -c1-64); fi
    [ -n "$want" ] || { echo "DIFF $o not in OLEAN.SHA256SUMS"; diff=$((diff+1)); continue; }
    n=$((n+1)); got=$(sha256sum < .lake/build/lib/lean/$o | cut -c1-64); [ "$got" = "$want" ] || { echo "DIFF olean $o"; diff=$((diff+1)); }
  done
done
t0=$(date +%s.%N); lake env leanchecker "$MP.Cells.${PC}_$CID" > "$R/leanchecker.txt" 2>&1; lrc=$?; t1=$(date +%s.%N)
echo "leanchecker $MP.Cells.${PC}_$CID rc $lrc, $(echo "$t1 - $t0" | bc) s; cell build CPU: $(grep "^$CID PASS" "$R/cells.out" | head -1)"
echo "kit $(awk '$1=="kit"{print $2}' $TD/MANIFEST) batch $B cell $CID: $n files compared"
[ $diff = 0 ] && { echo "BYTECMP SAME"; exit 0; } || { echo "BYTECMP DIFF ($diff files)"; exit 1; }
