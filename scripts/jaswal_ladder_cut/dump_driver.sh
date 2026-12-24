#!/bin/bash
# Restart-proof dumper for one triple type of a ladder cut file: chunks of CH cells; a chunk counts once its file is
# renamed into place (LCUT_ROOT/dump/NAME/TYPE/cNNN.tsv.gz). Rerun to resume; finished chunks are skipped.
# Adapted from scripts/jaswal_t2a_cut/dump_driver.sh.   usage: dump_driver.sh NAME TYPE [CH=24]
set -u
F=$1; T=$2; CH=${3:-24}
ROOT=${LCUT_ROOT:-$HOME/jaswal-ladder-cut}; TMP=${LCUT_WORK:-$HOME/lcut-work}; mkdir -p $TMP
KIT=$(cd $(dirname $0) && pwd)
ATL=${ATLAS:-$(cd $KIT/../.. && pwd)}
OUT=$ROOT/dump/$F/$T; mkdir -p $OUT
export PATH=$HOME/.elan/bin:$PATH
TIDX=$(python3 -c "print({'000':0,'001':1,'011':2,'111':3}['$T'])")
CM=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Cut.$F.C$T
CN=D4Packing.CasePairs.Ladder.Cut.$F.C$T
NC=$(grep -c "^/-- Cell [0-9]* of the chart" $ATL/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/Cut/$F/C$T.lean)
cd $ATL; mkdir -p scratch
sed -e "s/DATAMOD/$F/g" -e "s/CELLIMPORT/$CM/g" -e "s/CELLNS/$CN/g" -e "s/TYPEIDX/$TIDX/g" $KIT/DumpCell.lean.in > scratch/LDump_${F}_$T.lean
for ((lo=0; lo<NC; lo+=CH)); do
  f=$OUT/c$(printf %03d $lo).tsv.gz
  [ -s $f ] && continue
  DUMP_LO=$lo DUMP_HI=$((lo+CH)) DUMP_OUT=$TMP/tmp_${F}_${T}_$lo.tsv lake env lean --run scratch/LDump_${F}_$T.lean > $TMP/tmp_${F}_${T}_$lo.log 2>&1
  grep -q '^END' $TMP/tmp_${F}_${T}_$lo.tsv && gzip -c $TMP/tmp_${F}_${T}_$lo.tsv > $f.part && mv $f.part $f && rm $TMP/tmp_${F}_${T}_$lo.tsv \
    || { echo "DUMP FAIL $F $T $lo"; tail -5 $TMP/tmp_${F}_${T}_$lo.log; exit 1; }
done
echo DUMP_DONE $F $T cells=$NC
