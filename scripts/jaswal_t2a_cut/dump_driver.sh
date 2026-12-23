#!/bin/bash
# Restart-proof dumper: chunks of $CH cells per type; a chunk is done when its file is renamed to .tsv.
# Chunk files live in $OUT (project folder). Rerun the script to resume; finished chunks are skipped.
# usage: dump_driver.sh FILE(le|ge) TYPE(000..) NCELLS [CH=12]
set -u
F=$1; T=$2; NC=$3; CH=${4:-24}
ROOT=${C2720_ROOT:-/mnt/project-files/board-1215-sidework/BB7-T2a/c2720}; TMP=${C2720_WORK:-/home/user/w}
GEN=$(cd $(dirname $0) && pwd)
OUT=$ROOT/dump-v2/$F/$T; mkdir -p $OUT
export PATH=$HOME/.elan/bin:$PATH
cd ${ATLAS:-/home/user/atlas-lean}; mkdir -p scratch; cp $GEN/Dump_${F}_$T.lean scratch/
for ((lo=0; lo<NC; lo+=CH)); do
  f=$OUT/c$(printf %03d $lo).tsv.gz
  [ -s $f ] && continue
  DUMP_LO=$lo DUMP_HI=$((lo+CH)) DUMP_OUT=$TMP/tmp_${F}_${T}_$lo.tsv lake env lean --run scratch/Dump_${F}_$T.lean > $TMP/tmp_${F}_${T}_$lo.log 2>&1
  grep -q '^END' $TMP/tmp_${F}_${T}_$lo.tsv && gzip -c $TMP/tmp_${F}_${T}_$lo.tsv > $f.part && mv $f.part $f && rm $TMP/tmp_${F}_${T}_$lo.tsv
done
echo DONE $F $T
