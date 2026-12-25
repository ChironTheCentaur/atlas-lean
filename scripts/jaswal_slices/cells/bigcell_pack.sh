#!/usr/bin/env bash
# The PC's pack of big cells (g4/bigcell/BIGCELL.tsv): for every listed cell its dump extract, its slice's Tab and
# CellTab (RUNS/slices/<S>/, as prep_slice.sh saved them), its piece's table module (regenerated here with
# gen_cells.py from the deposit, as run_piece2.sh does; compared with this tree's copy when there is one), the engine
# check, one command line per cell (COMMANDS.txt, run on atlas-lean c1t2gg), and SHA256SUMS over every file.
# A listed cell whose dump extract is missing stops the pack (exit 1): nothing is written for a partial list.
# usage: bigcell_pack.sh OUTDIR      (OUTDIR = jaswal-sp4-data checkout's pc-transport/bigcell)
set -u
O=$1; ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
G4=/mnt/project-files/board-1215-sidework/BB7-T2f/g4; RUNS=${RUNS:-$G4/g4b_runsB}
BL=${BIGCELL_LIST:-$G4/bigcell/BIGCELL.tsv}; DEP=${DEP:-/tmp/dep/sphere-packing-dimension-4-data}
EN=${ENGINE_DIR:-/mnt/project-files/board-1215-sidework/JASWAL-FINISH/engine}
[ -s "$BL" ] || { echo "no big-cell list at $BL"; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/dumps" "$T/slices" "$T/tables" "$T/engine"
cp "$EN/check_engine.py" "$EN/ENGINE_B.json" "$T/engine/"; cp "$BL" "$T/BIGCELL.tsv"
: > "$T/COMMANDS.txt"
# fields 1-3 and 8 by awk: read with IFS=tab would merge empty fields (tab is IFS white space)
awk -F'\t' 'NR>1 && $3!=""{print $1, $2, $3, $8}' "$BL" | while read -r SL PC C DU; do
  case $DU in /*) ;; *) DU=$G4/corner-k16/$DU;; esac
  [ -s "$DU" ] || { echo "MISSING dump extract $DU"; exit 1; }
  gunzip -c "$DU" | awk -F'\t' -v c="$C" '$2=="OK"{n++; if($1!=c) b=1} END{exit (n!=1 || b)}' || { echo "dump extract $DU does not hold exactly $C"; exit 1; }
  cp "$DU" "$T/dumps/${SL}_${PC}_$C.dump.tsv.gz"
  if [ ! -d "$T/slices/$SL" ]; then mkdir -p "$T/slices/$SL"
    for m in Tab CellTab; do [ -s "$RUNS/slices/$SL/$m.lean" ] || { echo "MISSING $RUNS/slices/$SL/$m.lean"; exit 1; }
      cp "$RUNS/slices/$SL/$m.lean" "$T/slices/$SL/"; done; fi
  if [ ! -f "$T/tables/${SL}_$PC.lean" ]; then
    TY=$(echo "${PC%%_*}" | tr T t); BR=${PC#*_b}; BR=${BR%%_*}; CO=${PC##*_k}
    REL=$(awk -F'\t' -v s="$SL" -v t="$TY" -v b="$BR" -v c="$CO" '$3==s && $4==t && $5==b && $6==c {print $2}' "$RUNS/SWEEP_QUEUE.tsv")
    [ -n "$REL" ] || { echo "$SL $PC not in SWEEP_QUEUE"; exit 1; }
    MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL; NS=D4Packing.CasePairs.T2f.$SL
    python3 -I scripts/jaswal_slices/cells/gen_cells.py "$DEP" "$REL" "$TY" "$BR" "$CO" "$T/tables/${SL}_$PC.json" \
      --lean "$T/tables/${SL}_$PC.lean" --ns "$NS.Cells.$PC" --mod "$MP.Cells.$PC" > "$T/gen.log" 2>&1 || { echo "gen_cells $SL $PC failed"; exit 1; }
    rm -f "$T/tables/${SL}_$PC.json"
    for o in "$RUNS/${SL}_$PC/table.lean" "MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL/Cells/$PC.lean"; do
      [ -f "$o" ] && { cmp -s "$o" "$T/tables/${SL}_$PC.lean" || { echo "table $SL $PC differs from $o"; exit 1; }; }; done
  fi
  echo "bash scripts/jaswal_slices/cells/bigcell_one.sh \"\$PACK\" $SL $PC $C \"\$OUT\"" >> "$T/COMMANDS.txt"
done || exit 1
rm -f "$T/gen.log"
n=$(wc -l < "$T/COMMANDS.txt"); [ "$n" = "$(awk -F'\t' 'NR>1 && $3!=""' "$BL" | wc -l)" ] || { echo "commands $n != list"; exit 1; }
( cd "$T" && find . -type f ! -name SHA256SUMS | sort | sed 's|^\./||' | xargs sha256sum > SHA256SUMS )
mkdir -p "$O"; rm -rf "${O:?}/dumps" "${O:?}/slices" "${O:?}/tables" "${O:?}/engine"; cp -r "$T"/. "$O"/
( cd "$O" && sha256sum -c --quiet SHA256SUMS ) || { echo "read-back of $O failed"; exit 1; }
echo "packed $n cells into $O"
