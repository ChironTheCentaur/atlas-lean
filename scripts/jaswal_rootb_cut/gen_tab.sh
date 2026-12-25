#!/bin/bash
# gen_tab.sh m6|m7|m8 : FastTab module RootB/Cells/F28_20_<m>/Tab.lean (gen_tab_fex.py, no system lemmas).
# Env: ATLAS (checkout), CERTS (deposit certificates dir).
cd ${ATLAS:-/home/user/atlas-lean}; export PATH=$HOME/.elan/bin:$PATH
m=$1; f=F28_20_$m; P=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs; D=$(echo $P | tr . /)/RootB/Cells/$f; mkdir -p $D
python3 $(dirname $0)/gen_tab_fex.py $PWD ${CERTS:-/home/user/dep/dl/sphere-packing-dimension-4-data/certificates}/pairs/28-20/$m.json \
  $P.RootB.Data.$f D4Packing.CasePairs.Ordinary.$f $D/Tab.lean D4Packing.CasePairs.RootB.Cells.$f $P.T2d.TabScalars - -
rm -f $D/Tab.lean.json
