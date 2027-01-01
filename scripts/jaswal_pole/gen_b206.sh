#!/bin/bash
# gen_b206.sh t F J cid [plant] : generate one B2_06F FastFEx chart module
t=$1; F=$2; J=$3; cid=$4; plant=${5:-}
export PATH=$HOME/.elan/bin:$PATH
A=/home/user/atlas-lean; B=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d
rel=pairs/25-24/ball_2.06.json
sha=$(sha256sum /home/user/dep/dl/d/sphere-packing-dimension-4-data/certificates/$rel | cut -c1-64)
TT=$(echo $t | tr a-z A-Z); nm=${TT}_$cid${plant:+_$plant}
mkdir -p /home/user/work/charts
cd $A && python3 scripts/jaswal_t2b/gen_chart_fex.py --atlas $A \
  --tab-import $B.Triples.B2_06F.Tab --tab-pkg D4Packing.CasePairs.T2d.Triples.B2_06F --data-ns D4Packing.CasePairs.Ordinary.T2dB2_06 \
  --sys D4Packing.CasePairs.T2d.FB2_06.S --deposit "$rel" --sha $sha --t $t --F $F --J "$J" --cid $cid \
  --out $A/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Triples/B2_06F/$nm.lean \
  --ns D4Packing.CasePairs.T2d.Triples.B2_06F.$nm \
  --stats /home/user/work/charts/${t}_$cid${plant:+_$plant}.json --mode ${MODE:-auto} --probe-cache /home/user/work/charts/${t}_$cid.probe ${plant:+--plant $plant}
