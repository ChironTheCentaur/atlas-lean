#!/bin/bash
# build_closed.sh : after every chart is built (ord_driver.py), build the 23 files' Triples (build_triples.sh,
# one file at a time) and then Ordinary/Closed.lean with `lake env lean -o`, and print the axioms of
# `D4Packing.CasePairs.Ordinary.ordinary`. Run from the atlas-lean root. Never `lake build` these modules
# (the chart .olean files carry no lake trace, so lake would rebuild all 2,204 charts at once).
# Exit 0 and CLOSED_OK only if every Triples is TRIPLES_OK and the axiom line of `ordinary` is exactly
# [propext, Classical.choice, Quot.sound]. The axiom file is a `module`: a plain file imports every .olean.private
# of all 2,204 charts as well, and failed on 12-26 with "failed to read file ...F32_27/Tab.olean.private".
set -u
D=$(dirname "$0")
for f in 26-25 27-26 28-25 28-26 28-27 29-24 29-25 29-26 29-27 30-24 30-25 30-26 30-27 31-24 31-25 31-26 31-27 32-22 32-23 32-24 32-25 32-26 32-27; do
  bash $D/build_triples.sh $f | tail -1 | tee -a closed.log | grep -q "^TRIPLES_OK $f$" || { echo "STOP at $f (see closed.log)"; exit 1; }
done
R=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ordinary
lake env lean -o .lake/build/lib/lean/$R/Closed.olean $R/Closed.lean > closed_build.log 2>&1 || { echo "Closed.lean FAILED"; tail -20 closed_build.log; exit 1; }
ax=$(mktemp --suffix=.lean -p .); printf 'module\n\nimport MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Closed\n\n#print axioms D4Packing.CasePairs.Ordinary.ordinary\n' > $ax
out=$(lake env lean $ax 2>&1); rm -f $ax; echo "$out"
echo "$out" | grep -qx "'D4Packing.CasePairs.Ordinary.ordinary' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  && { echo CLOSED_OK; exit 0; } || { echo CLOSED_AXIOMS_BAD; exit 3; }
