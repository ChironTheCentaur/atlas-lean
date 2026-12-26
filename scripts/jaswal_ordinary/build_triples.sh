#!/bin/bash
# build_triples.sh <n-N> : compile a file's dispatch modules (T<ttt>.lean, then Triples.lean) with
# `lake env lean -o`, one at a time, against the chart .olean files ord_driver already wrote, and print
# the axioms of `triples`. It never runs `lake build` on the charts: ord_driver writes their .olean with
# `lake env lean -o`, which leaves no lake trace, so `lake build ...Triples` sees all charts as stale and
# rebuilds them in parallel (46 GB on the PC). Run from the atlas-lean root. Exit 0 only if every module
# compiles AND the axiom list is exactly [propext, Classical.choice, Quot.sound].
set -u
f=$1; t=${f/-/_}
R=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ordinary/Triples/F$t
O=.lake/build/lib/lean/$R
M=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F$t
mkdir -p $O
for c in $R/T*_c*.lean; do b=$(basename $c .lean)
  [ -f $O/$b.olean ] || { echo "MISSING chart olean $O/$b.olean (build the chart first)"; exit 2; }; done
for m in $(ls $R/T[0-9][0-9][0-9].lean | xargs -n1 basename | sed 's/\.lean//') Triples; do
  s=$(date +%s)
  lake env lean -o $O/$m.olean $R/$m.lean > /tmp/bt_${t}_${m}.log 2>&1; rc=$?
  echo "$m rc=$rc $(( $(date +%s)-s ))s"; [ $rc -eq 0 ] || { tail -20 /tmp/bt_${t}_${m}.log; exit 1; }
done
ax=$(mktemp --suffix=.lean -p .); printf 'import %s.Triples\n#print axioms D4Packing.CasePairs.Ordinary.Triples.F%s.triples\n' $M $t > $ax
out=$(lake env lean $ax 2>&1); rm -f $ax; echo "$out"
echo "$out" | grep -qx "'D4Packing.CasePairs.Ordinary.Triples.F$t.triples' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  && { echo "TRIPLES_OK $f"; exit 0; } || { echo "TRIPLES_AXIOMS_BAD $f"; exit 3; }
