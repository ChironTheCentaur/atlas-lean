#!/bin/bash
# regen_table_check.sh BATCH_DIR DEPOSIT ATLAS : route-C step 1 for one degree-16 batch (Python only, no Lean).
# BATCH_DIR holds the batch tar's MANIFEST, SOURCES.sha256; the batch name is read from MANIFEST, its queue line from
# SWEEP_QUEUE.tsv (G4 env, default the project copy). Regenerates the cell table Cells/<piece>.lean with the kit's own
# gen_cells.py at the MANIFEST's kit commit and compares its sha256 with SOURCES.sha256. Then a plant: the same call with
# gen_cells.py --plant cert (one Farkas multiplier changed) must give a different sha. Prints REGEN_TABLE PASS/FAIL.
set -u
B=$1; DEP=$2; A=$3; G4=${G4:-/mnt/project-files/board-1215-sidework/BB7-T2f/g4}
name=$(awk '$1=="batch"{print $2}' $B/MANIFEST); kit=$(awk '$1=="kit"{print $2}' $B/MANIFEST)
SL=${name%%_*}; PC=${name#*_}; TY=t$(echo $PC | sed 's/^T\([0-9]*\)_.*/\1/'); BR=$(echo $PC | sed 's/.*_b\([0-9]\)_.*/\1/'); CO=${PC##*_k}
line=$(awk -F'\t' -v s=$SL -v t=$TY -v b=$BR -v c=$CO '$3==s && $4==t && $5==b && $6==c' $G4/g4b_runsB/SWEEP_QUEUE.tsv)
REL=$(echo "$line" | cut -f2); [ -n "$REL" ] || { echo "REGEN_TABLE FAIL: $name not in SWEEP_QUEUE.tsv"; exit 1; }
X=$(mktemp -d); trap 'rm -rf $X' EXIT; git -C $A archive $kit scripts/jaswal_slices/cells | tar x -C $X || exit 1
MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL; NS=D4Packing.CasePairs.T2f.$SL
gen() { local pl=${2:-}; (cd $X && python3 -I scripts/jaswal_slices/cells/gen_cells.py $DEP $REL $TY $BR $CO $X/t.json --lean $X/$1 ${pl:+--plant $pl} --ns $NS.Cells.$PC --mod $MP.Cells.$PC > /dev/null 2>&1) && sha256sum < $X/$1 | cut -c1-64; }
want=$(grep "/Slices/$SL/Cells/$PC.lean\$" $B/SOURCES.sha256 | cut -c1-64)
got=$(gen T.lean); pl=$(gen P.lean cert)
echo "batch $name kit $kit rel $REL"; echo "want $want"; echo "got  $got"; echo "plant (gen_cells --plant cert) $pl"
[ -n "$want" ] && [ "$got" = "$want" ] && [ -n "$pl" ] && [ "$pl" != "$want" ] && { echo "REGEN_TABLE PASS"; exit 0; }
echo "REGEN_TABLE FAIL"; exit 1
