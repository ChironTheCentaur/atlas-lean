#!/usr/bin/env bash
# Cloud gate of the Cert2820F assembly (everything but the 12 Rows). Run from the atlas-lean root, lake on PATH.
# Last line: GATE PASS or GATE FAIL <step>. Steps: build (15 modules), audit (27 names, sets compared),
# plant_scal (Scal.neg without the triple bounds, shown false by #eval, must fail), plant_pair (m8 pair (0,0) bound below the row must fail),
# stub (12 Rows with every cell `sorry` -> Cert2820F builds, the test twin's axiom guard must FAIL, sorryAx shown),
# clean (regenerated sources byte-identical to the commit).
set -u
ROOT=$(pwd); W=${W:-/home/user/c2820gate}; mkdir -p $W; K=$ROOT/scripts/jaswal_c2820_cert
P=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs; PD=$ROOT/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs
ROWS_GEN=${ROWS_GEN:?path to gen_rows_2820.py (atlas-lean accf6670a7 scripts/jaswal_c2820_rows)}
fail() { echo "GATE FAIL $1"; exit 1; }
echo "commit $(git rev-parse HEAD) dirty $(git status --porcelain -uno | wc -l)"
[ "$(git status --porcelain -uno | wc -l)" = 0 ] || fail dirty
find $PD/RootB/Bind $PD/Ladder -name '*.lean' | sort | xargs sha256sum > $W/SOURCES.sha256
# build
for m in F28_20_m6Scalars F28_20_m7Scalars F28_20_m8Scalars F28_20_m6Psd F28_20_m7Psd F28_20_m8Psd \
  F28_20_m6Pairs F28_20_m7Pairs F28_20_m8Pairs F28_20_m6Cert F28_20_m7Cert F28_20_m8Cert \
  F28_20_m6Restate F28_20_m7Restate F28_20_m8Restate; do
  lake build $P.RootB.Bind.$m > $W/b_$m.log 2>&1 || fail "build $m"; echo "built $m"
done
# audit: every name exactly the three standard axioms, as sets
B=D4Packing.CasePairs.RootB.Bind
{ for k in 6 7 8; do echo "import $P.RootB.Bind.F28_20_m${k}Restate"; done
  for k in 6 7 8; do for n in Cert.cert Restate.triples_of Scal.ok Scal.neg Psd.psdQ Psd.psdF Pairs.pair_0_0 Pairs.pair_0_1 Pairs.pair_1_1; do
    echo "#print axioms $B.F28_20_m$k.$n"; done; done; } > $W/Audit.lean
lake env lean $W/Audit.lean > $W/audit.out 2>&1 || fail "audit run"
grep -o "^'[^']*' depends on axioms: \[propext, Classical.choice, Quot.sound\]$" $W/audit.out | cut -d"'" -f2 | sort > $W/got.txt
grep -o "#print axioms .*" $W/Audit.lean | cut -d' ' -f3 | sort > $W/want.txt
diff $W/want.txt $W/got.txt > /dev/null || fail audit
[ "$(grep -c "depends on axioms" $W/audit.out)" = 27 ] || fail "audit extra"
echo "audit 27/27 std (sets equal)"
# plant_scal
echo "import $P.RootB.Bind.F28_20_m8Scalars
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ladder D4Packing.CasePairs.Ordinary.F28_20_m8
#eval LRootB.negOK tab (D4Packing.CasePairs.RootB.X_28_20_m8.tab.rb lamS) ubar upP ([] : List ℤ)" > $W/PlantFalse.lean
lake env lean $W/PlantFalse.lean > $W/plant_false.out 2>&1 || fail "plant_scal eval"
[ "$(cat $W/plant_false.out)" = false ] || fail "plant_scal statement not false"
python3 $K/gen_cert_2820.py --plant > /dev/null
grep -q "upP (\[\] : List ℤ) = true" $PD/RootB/Bind/F28_20_m8Scalars.lean || fail "plant_scal not planted"
if lake env lean $PD/RootB/Bind/F28_20_m8Scalars.lean > $W/plant_scal.out 2>&1; then fail plant_scal; fi
grep -q "error" $W/plant_scal.out || fail "plant_scal no error"
python3 $K/gen_cert_2820.py > /dev/null; echo "plant_scal red"
# plant_pair
python3 $K/gen_pairs_2820.py F28_20_m8 $W/PairsPlant.lean --plant 0 > $W/plant_pair_gen.out 2>&1 || fail "plant_pair gen"
if lake env lean $W/PairsPlant.lean > $W/plant_pair.out 2>&1; then fail plant_pair; fi
grep -q "error" $W/plant_pair.out || fail "plant_pair no error"; echo "plant_pair red"
# stub: generated Rows with every cell sorry (TEST ONLY), the closing module and its guard
for k in 6 7 8; do for T in 000 001 011 111; do
  ATL=$ROOT python3 $ROWS_GEN F28_20_m$k $T $PD/RootB/Cells/F28_20_m$k/Rows$T.lean --stub-missing > /dev/null || fail "stub gen"
done; done
lake build $P.RootB.Cert2820F > $W/stub_build.log 2>&1 || fail "stub build"
echo "import $P.RootB.Cert2820F
#print axioms D4Packing.CasePairs.RootB.cert2820F" > $W/StubAx.lean
lake env lean $W/StubAx.lean > $W/stub_ax.out 2>&1 || fail "stub ax"
grep -q "sorryAx" $W/stub_ax.out || fail "stub no sorryAx"
if lake env lean $ROOT/MathlibExtTest/Geometry/SpherePackingDimensionFour/Cases/Pairs/RootB/Cert2820F.lean > $W/stub_guard.out 2>&1; then fail "stub guard green"; fi
echo "stub: Cert2820F builds on 12 stubbed rows, shows sorryAx, test guard red"
for k in 6 7 8; do rm -f $PD/RootB/Cells/F28_20_m$k/Rows*.lean; done
rm -rf $ROOT/.lake/build/lib/lean/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/RootB/Cells/F28_20_m*/Rows* \
       $ROOT/.lake/build/lib/lean/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/RootB/Cert2820F.*
# clean
[ "$(git status --porcelain | wc -l)" = 0 ] || { git status --porcelain; fail clean; }
find $PD/RootB/Bind $PD/Ladder -name '*.lean' | sort | xargs sha256sum | diff - $W/SOURCES.sha256 > /dev/null || fail "clean sha"
echo "GATE PASS $(git rev-parse HEAD)"
