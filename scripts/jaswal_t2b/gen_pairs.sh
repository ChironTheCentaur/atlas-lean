#!/bin/bash
cd ${ATLAS:-/home/user/atlas-lean}; export PATH=$HOME/.elan/bin:$PATH
m=$1; f=$2; P=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs
${D4PY:-/home/user/dep/d4env/bin/python} -I ${GEN:-/mnt/project-files/board-1215-sidework/JASWAL-FINISH/generators}/gen_pairs_box.py $PWD ${CERTS:-/home/user/dep/dl/sphere-packing-dimension-4-data/certificates}/$f $P.T2b.Data.$m D4Packing.CasePairs.T2b.$m $(echo $P | tr . /)/T2b/Pairs/P$m.lean D4Packing.CasePairs.T2b.P$m $3
