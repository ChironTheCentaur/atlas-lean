#!/bin/bash
# gen_chart.sh MOD t F J cid [plant]   (MOD e.g. F27_24A_1)
M=$1; t=$2; F=$3; J=$4; cid=$5; plant=${6:-}
B=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b
rel=$(awk -v m=$M '$1==m {print $2}' ${WORK:-/home/user/work}/files.tsv)
sha=$(sha256sum ${CERTS:-/home/user/dep/dl/sphere-packing-dimension-4-data/certificates}/$rel | cut -c1-64)
TT=$(echo $t | tr a-z A-Z)
out=${ATLAS:-/home/user/atlas-lean}/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2b/Triples/$M/${TT}_$cid${plant:+_$plant}.lean
mkdir -p ${WORK:-/home/user/work}/charts/$M
LEAN_LOCK=${PROBE_LOCK:-$LEAN_LOCK} python3 ${GEN:-/mnt/project-files/board-1215-sidework/JASWAL-FINISH/generators}/gen_chart_fex.py --atlas ${ATLAS:-/home/user/atlas-lean} \
  --tab-import $B.Triples.$M.Tab --tab-pkg D4Packing.CasePairs.T2b.Triples.$M --data-ns $M --open D4Packing.CasePairs.T2b \
  --sys sys_$M --deposit "$rel" --sha $sha --t $t --F $F --J "$J" --cid $cid --c $(case $M in F27_24B_*) echo 3;; *) echo 2;; esac) \
  --out $out --ns D4Packing.CasePairs.T2b.Triples.$M.${TT}_$cid${plant:+_$plant} \
  --stats ${WORK:-/home/user/work}/charts/$M/${t}_$cid${plant:+_$plant}.json --mode ${MODE:-auto} --probe-cache ${WORK:-/home/user/work}/charts/$M/${t}_$cid.probe ${plant:+--plant $plant} ${GENARGS:-}
