#!/bin/bash
# glue_tabA.sh ATLAS K LO_HI : per-file glue of a single-count tabA slice (files 1-3), from gen_glue_pole.py's
# c241 slice template with the tabA names (sA_K, AK_caps, AK_cnt1, AK_below, bAK, wAK, T2dScalarsA, T2d.ScalarsA).
set -eu
A=$1; k=$2; f=$3; D=$(dirname "$0")
O=$A/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Files/FA$f.lean
python3 -I $D/gen_glue_pole.py $A T2dA$f PA$f slice:24 $O
python3 -I $D/rename_tabA.py $O $k
