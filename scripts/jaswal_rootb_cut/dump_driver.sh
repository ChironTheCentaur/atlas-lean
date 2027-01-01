#!/bin/bash
# Restart-proof dumper (port of scripts/jaswal_t2a_cut/dump_driver.sh): chunks of $CH cells per type;
# a chunk counts once its .tsv.gz is renamed into place. Rerun to resume; finished chunks are skipped.
# usage: dump_driver.sh FILE(F28_20_m6..) TYPE(000..) NCELLS [CH=24]
set -u
F=$1; T=$2; NC=$3; CH=${4:-24}
ROOT=${R2820_ROOT:-/mnt/project-files/board-1215-sidework/BB7-rootb/c2820}; TMP=${R2820_WORK:-/home/user/w}
GEN=$(cd $(dirname $0) && pwd)
OUT=$ROOT/dump/$F/$T; mkdir -p $OUT $TMP
export PATH=$HOME/.elan/bin:$PATH
cd ${ATLAS:-/home/user/atlas-lean}; mkdir -p scratch
TI=$(python3 -c "print({'000':0,'001':1,'011':2,'111':3}['$T'])")
B=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cells
sed -e "s/CELLIMPORT/$B.$F.Cut.L$T/" -e "s/CELLNS/D4Packing.CasePairs.RootB.Cells.$F.L$T/" \
    -e "s/TYPEIDX/$TI/" -e "s/DATAMOD/$F/g" $GEN/DumpCell.lean > scratch/Dump_${F}_$T.lean
for ((lo=0; lo<NC; lo+=CH)); do
  f=$OUT/c$(printf %03d $lo).tsv.gz
  [ -s $f ] && continue
  DUMP_LO=$lo DUMP_HI=$((lo+CH)) DUMP_OUT=$TMP/tmp_${F}_${T}_$lo.tsv lake env lean --run scratch/Dump_${F}_$T.lean > $TMP/tmp_${F}_${T}_$lo.log 2>&1
  grep -q '^END' $TMP/tmp_${F}_${T}_$lo.tsv && gzip -c $TMP/tmp_${F}_${T}_$lo.tsv > $f.part && mv $f.part $f && rm $TMP/tmp_${F}_${T}_$lo.tsv
done
echo DONE $F $T
