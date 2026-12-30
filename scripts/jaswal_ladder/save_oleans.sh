#!/bin/bash
# save_oleans.sh N m : the build outputs of a finished file, for a container that assembles it without rebuilding.
# Writes $SAVE/F<N>_<m>/oleans.tgz (or oleans.tgz.part_*, join with cat; the folder takes no file over about 500 MB) and
# oleans.txt (sha256 of the whole archive, commit, sha256 of charts_all.tgz). Refuses if Lake finds an output out of date.
. $(dirname $0)/env.sh
NAME=F$1_$2; S=${SAVE:?}/$NAME; T=$RUNS/$NAME
cd $ATLAS || exit 1
[ -f $S/charts_all.tgz ] || { echo "no charts_all.tgz for $NAME: finish the file first"; exit 1; }
L=${LDIR#$ATLAS/}
lake build --no-build $LPKG.$NAME.Tri > $T/oleans.log 2>&1 || { echo "OLEANS_FAIL $NAME: outputs are not up to date"; tail -3 $T/oleans.log; exit 1; }
# outputs of the current sources only: earlier layouts of a chart can leave others behind
for f in $L/$NAME/*.lean $L/${NAME}Sym.lean; do
  [ -f $f ] || continue
  m=${f%.lean}
  for r in .lake/build/lib/lean .lake/build/ir; do
    for g in $r/$m.*; do [ -f $g ] && echo $g; done
  done
done > $T/oleans.lst
[ $(grep -c '\.olean$' $T/oleans.lst) = $(ls $L/$NAME/*.lean $L/${NAME}Sym.lean 2>/dev/null | wc -l) ] || { echo "OLEANS_FAIL $NAME: a module has no olean"; exit 1; }
tar czf $T/oleans.tgz -T $T/oleans.lst || exit 1
rm -f $S/oleans.tgz $S/oleans.tgz.part_*
if [ $(stat -c %s $T/oleans.tgz) -gt 450000000 ]; then split -b 400M $T/oleans.tgz $S/oleans.tgz.part_ || exit 1
else cp $T/oleans.tgz $S/oleans.tgz || exit 1; fi
h=$(sha256sum < $T/oleans.tgz | cut -c1-64); sleep 12
[ "$(cat $S/oleans.tgz* | sha256sum | cut -c1-64)" = $h ] || { echo "OLEANS_FAIL $NAME: read-back differs"; exit 1; }
printf 'sha256 %s\ncommit %s\ncharts_all.tgz sha256 %s\nmodules %s\n' $h $(git rev-parse HEAD) $(sha256sum < $S/charts_all.tgz | cut -c1-64) \
  $(grep -c '\.olean$' $T/oleans.lst) > $S/oleans.txt
rm $T/oleans.tgz
echo "OLEANS_SAVED $NAME"; cat $S/oleans.txt; ls -la $S | grep oleans
