# cells_prep.sh (sourced by bytecmp_cell.sh and pilot_B.sh; needs WT B DEP TAG): the batch's per-slice modules, cell
# table and dump, regenerated at the worktree's commit with the kit's own scripts (as run_piece2.sh does, up to the cells).
# Sets SL PC TY BR CO REL MP DP NS R L D. Each step skips an output that exists (the kit's rule), so a restart redoes little.
G4=${G4:-/mnt/project-files/board-1215-sidework/BB7-T2f/g4}
SL=${B%%_*}; PC=${B#*_}; TY=t$(echo $PC | sed 's/^T\([0-9]*\)_.*/\1/'); BR=$(echo $PC | sed 's/.*_b\([0-9]\)_.*/\1/'); CO=${PC##*_k}
REL=$(awk -F'\t' -v s=$SL -v t=$TY -v b=$BR -v c=$CO '$3==s && $4==t && $5==b && $6==c{print $2}' $G4/g4b_runsB/SWEEP_QUEUE.tsv)
[ -n "$REL" ] || { echo "$TAG FAIL: $B not in SWEEP_QUEUE.tsv"; exit 1; }
cd "$WT" || exit 1
MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL
NS=D4Packing.CasePairs.T2f.$SL
W=${WORK:-$WT/.$TAG}; R=$W/${B}; L=$W/L_$B; mkdir -p "$R" "$L" "$DP/Cells" scratch
echo "[$(date -u +%T)] prep_slice $SL"; bash scripts/jaswal_slices/cells/prep_slice.sh "$DEP" "$REL" "$SL" || { echo "$TAG FAIL: prep_slice"; exit 1; }
python3 -I scripts/jaswal_slices/cells/gen_cells.py "$DEP" "$REL" "$TY" "$BR" "$CO" "$R/table.json" \
  --lean "$DP/Cells/$PC.lean" --ns "$NS.Cells.$PC" --mod "$MP.Cells.$PC" || { echo "$TAG FAIL: gen_cells"; exit 1; }
lake build "$MP.Cells.$PC" > "$R/table.log" 2>&1 || { echo "$TAG FAIL: table build"; exit 1; }
D=$W/${B}.dump.tsv
if ! tail -1 "$D" 2>/dev/null | grep -q '^END'; then
  sed -e "s/SLICE/$SL/g" -e "s/CELLSMOD/$MP.Cells.$PC/" -e "s/CELLSNS/$NS.Cells.$PC/g" -e "s/TNAME/$TY/" \
    scripts/jaswal_slices/cells/DumpCells.lean > "scratch/Dump_$B.lean"
  scripts/jaswal_slices/cells/k16.sh "$SL" "scratch/Dump_$B.lean" || { echo "$TAG FAIL: dump k16"; exit 1; }
  DUMP_OUT="$D" lake env lean --run "scratch/Dump_$B.lean" > "$R/dump.log" 2>&1
  tail -1 "$D" | grep -q '^END' || { echo "$TAG FAIL: dump"; exit 1; }
fi
cp "$R/table.json" "$L/table.json" 2>/dev/null
