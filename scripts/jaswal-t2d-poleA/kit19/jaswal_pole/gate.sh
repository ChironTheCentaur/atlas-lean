#!/bin/bash
# gate.sh : scripted check of the pole (ubar = 0) extension of FastFEx, on the bytes of this checkout.
# PASS needs every line below green; each check has a planted control that must be red.
set -u
A=${ATLAS:-/home/user/atlas-lean}; cd $A; export PATH=$HOME/.elan/bin:$PATH
OUT=${OUT:-/tmp/pole_gate}; mkdir -p $OUT; fail=0
R=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs
D=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs
ok() { echo "PASS $1"; }; bad() { echo "FAIL $1"; fail=1; }
echo "HEAD $(git rev-parse HEAD)"
# 0. engine B untouched
python3 -I ${ENGINE_DIR:-/mnt/project-files/board-1215-sidework/JASWAL-FINISH/engine}/check_engine.py $A > $OUT/engine.txt; rc=$?
cat $OUT/engine.txt; [ $rc = 0 ] && ok "engine B unchanged" || bad "engine B changed"
sha256sum $D/T2a/W19/FExPole.lean $D/T2a/PoleCharts.lean $D/T2d/Triples/B2_06F/*.lean
# 1. builds (lake's exit status is the property here: a module with an error does not build)
rc=0; : > $OUT/build.log   # one target at a time: chart modules peak 7-11 GB each
for m in $R.T2a.PoleCharts $R.T2a.W19.FExPole $R.T2d.Triples.B2_06F.PoleGuards $R.T2d.Triples.B2_06F.T001_c01 \
    $R.T2d.Triples.B2_06F.T001_c02 $R.T2d.Triples.B2_06F.T000_c03; do
  lake build $m >> $OUT/build.log 2>&1 || rc=1
done
[ $rc = 0 ] && ok "build (rc=$rc)" || bad "build (rc=$rc)"
# 2. axioms: exact standard set on every target; control = a sorry theorem must show sorryAx
cat > $OUT/Ax.lean <<'LEAN'
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T001_c01
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T001_c02
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.PoleGuards
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.T000_c03
set_option linter.all false
theorem plantSorry : False := sorry
#print axioms D4Packing.CasePairs.T2d.Triples.B2_06F.T001_c01.c01
#print axioms D4Packing.CasePairs.T2d.Triples.B2_06F.T001_c02.c02
#print axioms D4Packing.CasePairs.T2a.tripleCharts_of_pole
#print axioms D4Packing.CasePairs.T2a.W19.FExBridge.chartOK_of_FEx_piecesP
#print axioms D4Packing.CasePairs.T2a.W19.FExBridge.cellOK_of_cutPiecesP
#print axioms D4Packing.CasePairs.T2a.W19.FExBridge.cellOK_of_cutPieces_groupsP
#print axioms D4Packing.CasePairs.T2d.Triples.B2_06F.T000_c03.c03
#print axioms D4Packing.CasePairs.T2d.Triples.B2_06F.PoleGuards.pole_some_true_refused
#print axioms D4Packing.CasePairs.T2d.Triples.B2_06F.PoleGuards.pole_free_refused
#print axioms plantSorry
LEAN
lake env lean $OUT/Ax.lean > $OUT/ax.log 2>&1
tr '\n' ' ' < $OUT/ax.log | sed 's/  */ /g' | grep -o "'[^']*' depends on axioms: \[[^]]*\]" > $OUT/ax.txt
n_std=$(grep -v plantSorry $OUT/ax.txt | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]")
[ "$n_std" = 9 ] && ok "axioms std 9/9" || bad "axioms std $n_std/9"
grep plantSorry $OUT/ax.txt | grep -q sorryAx && ok "axiom control red (sorryAx seen)" || bad "axiom control"
# 3. guards hold by kernel (built in 1): pole at ubar / free refused, pole at 0 and non-pole accepted.
grep -c "theorem pole_some_false_ok\|theorem pole_some_true_refused\|theorem pole_free_refused\|theorem nonpole_ok" \
  $D/T2d/Triples/B2_06F/PoleGuards.lean | grep -qx 4 && ok "guards present (4)" || bad "guards"
# 4. planted control: the real chart with the pole mark moved to ubar must be refused at hFEx
P=$OUT/T001_c01_poletrue.lean
sed 's/private def F_ch : Fin 3 → Option Bool := !\[none, some false, some false\]/private def F_ch : Fin 3 → Option Bool := ![none, some false, some true]/' \
  $D/T2d/Triples/B2_06F/T001_c01.lean > $P
cmp -s $P $D/T2d/Triples/B2_06F/T001_c01.lean && bad "plant did not change the file"
L=$(grep -n "^private theorem hFEx" $P | cut -d: -f1)
lake env lean -DmaxErrors=1000 $P > $OUT/plant.log 2>&1
grep -q "^$P:$((L+2)):2: error" $OUT/plant.log && ok "plant pole=some true red at hFEx (line $((L+2)))" || bad "plant not red at hFEx"
[ $fail = 0 ] && echo "GATE PASS" || echo "GATE FAIL"
