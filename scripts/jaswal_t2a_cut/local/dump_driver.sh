#!/bin/bash
# Restart-proof dumper: chunks of $CH cells per type; a chunk is done when its file is renamed to .tsv.
# Chunk files live in $OUT (project folder). Rerun the script to resume; finished chunks are skipped.
# usage: dump_driver.sh FILE(le|ge) TYPE(000..) NCELLS [CH=12]
set -u
# one dumper per (file, type): a second runner waits here, then finds the chunks done and skips them
mkdir -p /home/user/w/locks
[ -z "${DUMP_LOCKED:-}" ] && exec env DUMP_LOCKED=1 flock /home/user/w/locks/dump_$1_$2 bash "$0" "$@"
F=$1; T=$2; NC=$3; CH=${4:-24}
OUT=/home/user/w/dump-v2/$F/$T; mkdir -p $OUT
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/atlas-lean
for ((lo=0; lo<NC; lo+=CH)); do
  f=$OUT/c$(printf %03d $lo).tsv.gz
  [ -s $f ] && continue
  DUMP_LO=$lo DUMP_HI=$((lo+CH)) DUMP_OUT=/home/user/w/tmp_${F}_${T}_$lo.tsv lake env lean --run scratch/Dump_${F}_$T.lean > /home/user/w/tmp_${F}_${T}_$lo.log 2>&1
  grep -q '^END' /home/user/w/tmp_${F}_${T}_$lo.tsv && gzip -c /home/user/w/tmp_${F}_${T}_$lo.tsv > $f.part && mv $f.part $f && rm /home/user/w/tmp_${F}_${T}_$lo.tsv
done
echo DONE $F $T
