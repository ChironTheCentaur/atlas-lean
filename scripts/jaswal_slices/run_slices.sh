#!/bin/bash
# generates Data.lean + Pairs.lean per slice; skips finished ones (restart-proof)
DEP=/home/user/dl/sphere-packing-dimension-4-data
G4=/mnt/project-files/board-1215-sidework/BB7-T2f/g4
ROOT=/home/user/atlas-lean/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices
for f in $DEP/certificates/pairs/26-24/slice_*.json; do
  b=$(basename $f .json); lo=${b#slice_}; lo=${lo%%-*}; tag=S$(echo $lo | tr -d . | cut -c1-4)
  while [ ${#tag} -lt 5 ]; do tag=${tag}0; done
  [ $tag = S2250 ] && continue
  d=$ROOT/$tag; mkdir -p $d
  if [ ! -s $d/Data.lean ]; then
    python3 -I $G4/gen_slice_data.py $DEP $f $d/Data.lean D4Packing.CasePairs.T2f.$tag > slices/$tag.data.log 2>&1 || { echo "$tag DATA FAIL"; rm -f $d/Data.lean; continue; }
  fi
  if [ ! -s $d/Pairs.lean ]; then
    python3 -I /home/user/atlas-lean/scripts/jaswal_slices/gen_slice_pairs.py $DEP $f $d/Pairs.lean D4Packing.CasePairs.T2f.$tag MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$tag.Data > slices/$tag.pairs.log 2>&1 || { echo "$tag PAIRS FAIL"; rm -f $d/Pairs.lean; continue; }
  fi
  echo "$tag ok $(tail -1 slices/$tag.pairs.log)"
done
