#!/bin/bash
# gen_tab.sh MOD RELFILE
cd ${ATLAS:-/home/user/atlas-lean}; export PATH=$HOME/.elan/bin:$PATH
m=$1; f=$2; P=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs; D=$(echo $P | tr . /)/T2b/Triples/$m; mkdir -p $D
CAST_B="D4Packing.CasePairs.T2b.b_$m" CAST_W="D4Packing.CasePairs.T2b.w_$m" SYS_HH="D4Packing.CasePairs.T2b.hh_$m r" python3 ${GEN:-/mnt/project-files/board-1215-sidework/JASWAL-FINISH/generators}/gen_tab_fex.py $PWD ${CERTS:-/home/user/dep/dl/sphere-packing-dimension-4-data/certificates}/$f $P.T2b.Data.$m D4Packing.CasePairs.T2b.$m $D/Tab.lean D4Packing.CasePairs.T2b.Triples.$m.Tab $P.T2b.$(case $m in F27_24B_*) echo Systems3;; *) echo Systems;; esac) D4Packing.CasePairs.T2b.sys_$m "D4Packing.CasePairs.T2b.hn_$m r"
