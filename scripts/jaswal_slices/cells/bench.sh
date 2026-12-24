#!/bin/bash
# bench: regenerate cells with the new generator and time Lean on each alone. args: PC TNAME cid...
cd /home/user/atlas-lean; export PATH=/root/.elan/bin:$PATH
M=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2275.Cells
D=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/S2275/Cells
PC=$1; TN=$2; shift
for c in "$@"; do
  f=$D/${PC}_$c.lean; o=/home/user/work/bench/${PC}_$c
  s=$(date +%s.%N)
  python3 -I scripts/jaswal_slices/cells/gen_cellfex.py /home/user/work/cells/S2275_$PC.tsv $c $f --mod $M.${PC}_$c --slice S2275 --cells $M.$PC --cellns D4Packing.CasePairs.T2f.S2275.Cells.$PC --tname $TN --stats $o.json --max-boxes 8000 > $o.gen 2>&1 ||
  python3 -I scripts/jaswal_slices/cells/gen_cellfex.py /home/user/work/cells/S2275_$PC.tsv $c $f --mod $M.${PC}_$c --slice S2275 --cells $M.$PC --cellns D4Packing.CasePairs.T2f.S2275.Cells.$PC --tname $TN --stats $o.json --Br 44 --Bp 60 > $o.gen 2>&1 || { echo "$PC $c GENFAIL"; continue; }
  g=$(echo "$(date +%s.%N) - $s" | bc); s=$(date +%s.%N)
  lake env lean $f > $o.log 2>&1; rc=$?
  l=$(echo "$(date +%s.%N) - $s" | bc); e=$(grep -c "error" $o.log)
  echo "$PC $c gen=$g lean=$l rc=$rc errors=$e $(grep -o '"stats.*' $o.json) size=$(stat -c %s $f)"
done
