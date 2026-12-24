#!/bin/bash
# save_all.sh N m : a finished file's charts, dispatches, theorem and axioms as one archive $SAVE/F<N>_<m>/charts_all.tgz.
# The archive is read back and compared with the sources here; only then are the partial charts_<time>*.tgz removed.
. $(dirname $0)/env.sh
NAME=F$1_$2; S=${SAVE:?}/$NAME; T=$RUNS/$NAME/readback
cd $ATLAS || exit 1
L=${LDIR#$ATLAS/}/$NAME
n=$(ls $L | grep -c '^T[01]*_c[0-9]*\.lean$'); [ $n = 104 ] && [ -f $L/Tri.lean ] || { echo "SAVE_FAIL $NAME: $n charts"; exit 1; }
tar czf $RUNS/$NAME/charts_all.tgz $L -C $RUNS/$NAME axioms.txt state.jsonl || exit 1
cp $RUNS/$NAME/charts_all.tgz $S/.charts_all.tmp && mv $S/.charts_all.tmp $S/charts_all.tgz || exit 1
sleep 12; mkdir -p $T && tar xzf $S/charts_all.tgz -C $T && diff -r $T/$L $L && diff $T/axioms.txt $RUNS/$NAME/axioms.txt || { echo "SAVE_FAIL $NAME: read-back differs"; exit 1; }
rm -r "${RUNS:?}/${NAME:?}/readback"
for f in $S/charts_[0-9]*.tgz $S/tri.tgz; do [ -f "$f" ] && rm "$f"; done
echo "SAVED $NAME: 104 charts, sha256 $(sha256sum < $S/charts_all.tgz | cut -c1-16)"
