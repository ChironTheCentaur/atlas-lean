#!/bin/bash
# Gate for the ladder PSD forms and discounts (Ladder/Bind/F*Psd.lean, Ladder/Disc.lean, Bind/F22_9Disc.lean,
# Ladder/FieldsT.lean). Usage (atlas-lean root, elan on PATH, the F*Psd modules built): gate_psd.sh OUT
#   1. regenerate: gen_psd.py (matrices from Lean's own #eval of tab) and gen_fields.py reproduce the committed
#      modules byte for byte
#   2. build; #print axioms of every exported theorem shows the standard axioms only
#   3. plants that must fail: a rounded congruence with one diagonal entry negated (gen_psd.py --plant cong, F23_5),
#      the discount check on N22 m9 with ū_0 raised by 1/10 (check = true fails AND check = false builds),
#      the Psd of 22-6 given for 22-7 in FieldsT, and a sorry (builds; the axiom check must catch it)
set -u
OUT=$1
exec > >(tee "$OUT") 2>&1
PKG=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder
DIR=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder
FILES="F22_6 F22_7 F22_8 F22_9 F23_5 F23_6 F23_7 F23_8"
fail=0
echo "head $(git rev-parse HEAD)  date $(date -u +%FT%TZ)"
echo "== 1. regenerate"
for f in $FILES; do cp $DIR/Bind/${f}Psd.lean /tmp/gate_psd_$f.lean; done; cp $DIR/FieldsT.lean /tmp/gate_psd_FieldsT.lean
for f in $FILES; do python3 -I scripts/jaswal_ladder/psd/gen_psd.py $f > /dev/null || { echo "GEN_FAIL $f"; fail=1; }; done
python3 -I scripts/jaswal_ladder/uv/gen_fields.py > /dev/null
for f in $FILES; do
  if cmp -s $DIR/Bind/${f}Psd.lean /tmp/gate_psd_$f.lean; then echo "REGEN_OK ${f}Psd $(sha256sum < $DIR/Bind/${f}Psd.lean | cut -c1-64)"
  else echo "REGEN_DIFF ${f}Psd"; fail=1; fi
done
if cmp -s $DIR/FieldsT.lean /tmp/gate_psd_FieldsT.lean; then echo "REGEN_OK FieldsT"; else echo "REGEN_DIFF FieldsT"; fail=1; fi
sha256sum $DIR/Disc.lean $DIR/Bind/F22_9Disc.lean | sed 's/^/SHA /'
echo "== 2. build + axioms"
lake build $PKG.FieldsT > /tmp/gate_psd_build.log 2>&1
rc=$?; echo "BUILD_RC=$rc"; [ $rc -eq 0 ] || { grep -m5 "error" /tmp/gate_psd_build.log; fail=1; }
AX=/tmp/gate_psd_ax.lean
{ echo "import $PKG.FieldsT"
  for f in $FILES; do for t in psdQ psdF; do echo "#print axioms D4Packing.CasePairs.Ladder.$f.Psd.$t"; done; done
  for t in discountOK_of hmax_two γ_eq; do echo "#print axioms D4Packing.CasePairs.Ladder.LDisc.$t"; done
  echo "#print axioms D4Packing.CasePairs.Ladder.F22_9.DiscP.disc"
  for t in certLadder22F_of_triples cert23Steps_of_triples; do echo "#print axioms D4Packing.CasePairs.Ladder.FieldsT.$t"; done; } > $AX
lake env lean $AX > /tmp/gate_psd_ax.out 2>&1
want=$(( 16 + 3 + 1 + 2 ))
nstd=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" /tmp/gate_psd_ax.out)
nall=$(grep -c "depends on axioms" /tmp/gate_psd_ax.out)
echo "AXIOMS std=$nstd of $nall lines, want $want"
[ "$nstd" -eq "$want" ] && [ "$nall" -eq "$want" ] || { head /tmp/gate_psd_ax.out; fail=1; }
echo "== 3. plants (each must fail)"
mkdir -p $DIR/Bind/Plant
red() {  # name : the build log of Plant/name must show an error
  lake build $PKG.Bind.Plant.$1 > /tmp/gate_plant_$1.log 2>&1; local rc=$?
  if [ $rc -ne 0 ] && grep -q "error" /tmp/gate_plant_$1.log; then echo "PLANT_RED $1 ($(grep -m1 -o 'error: [^:]*:[0-9]*:[0-9]*: [A-Za-z ]*' /tmp/gate_plant_$1.log | sed 's|.*/||'))"
  else echo "PLANT_GREEN $1 rc=$rc"; fail=1; fi
}
green() {
  lake build $PKG.Bind.Plant.$1 > /tmp/gate_plant_$1.log 2>&1 && echo "TWIN_GREEN $1" || { echo "TWIN_RED $1"; grep -m3 error /tmp/gate_plant_$1.log; fail=1; }
}
# congruence: negated diagonal entry in the first certificate of F23_5
cp $DIR/Bind/F23_5Psd.lean /tmp/gate_psd_keep.lean
python3 -I scripts/jaswal_ladder/psd/gen_psd.py F23_5 --plant cong > /dev/null
sed -e 's/^namespace D4Packing.CasePairs.Ladder.F23_5.Psd$/namespace D4Packing.CasePairs.Ladder.F23_5.Psd.PlantCong/' \
    -e 's/^end D4Packing.CasePairs.Ladder.F23_5.Psd$/end D4Packing.CasePairs.Ladder.F23_5.Psd.PlantCong/' $DIR/Bind/F23_5Psd.lean > $DIR/Bind/Plant/cong.lean
cp /tmp/gate_psd_keep.lean $DIR/Bind/F23_5Psd.lean
cmp -s $DIR/Bind/Plant/cong.lean $DIR/Bind/F23_5Psd.lean && { echo "PLANT_NOCHANGE cong"; fail=1; } || red cong
# discount: ū_0 raised by 1/10 (the margin factor max 0 (1 - ū_r - max ū) shrinks); twin "= false" must build
for tw in T F; do v=$([ $tw = T ] && echo true || echo false)
  printf 'module\n\npublic import %s.Disc\npublic import %s.DataM.F22_9\n\n@[expose] public section\n\nnamespace D4Packing.CasePairs.Ladder.F22_9.PlantDisc%s\nopen D4Packing.CasePairs.Ladder D4Packing.CasePairs.Ladder.F22_9 D4Packing.CasePairs.Ladder.LDisc\n\ntheorem planted : (match tabM.mode with | .disc d => discOK d (fun r => ubar r + if r = 0 then 1/10 else 0) tab.fd.K | _ => true) = %s := by decide +kernel\n\nend D4Packing.CasePairs.Ladder.F22_9.PlantDisc%s\n' $PKG $PKG $tw $v $tw > $DIR/Bind/Plant/disc$tw.lean
done
red discT; green discF
# FieldsT: the Psd of 22-6 given for 22-7
sed -e 's/t7 ⟨F22_7.Psd.psdQ, F22_7.Psd.psdF⟩/t7 ⟨F22_6.Psd.psdQ, F22_6.Psd.psdF⟩/' \
    -e 's/^namespace D4Packing.CasePairs.Ladder.FieldsT$/namespace D4Packing.CasePairs.Ladder.FieldsT.PlantSwap/' \
    -e 's/^end D4Packing.CasePairs.Ladder.FieldsT$/end D4Packing.CasePairs.Ladder.FieldsT.PlantSwap/' $DIR/FieldsT.lean > $DIR/Bind/Plant/swap.lean
grep -q "t7 ⟨F22_6.Psd.psdQ" $DIR/Bind/Plant/swap.lean && red swap || { echo "PLANT_NOCHANGE swap"; fail=1; }
# sorry
printf 'module\n\npublic import %s.FieldsT\n\n@[expose] public section\n\nnamespace D4Packing.CasePairs.Ladder.PlantSorry\n\ntheorem planted : (1 : ℕ) = 2 := by sorry\n\nend D4Packing.CasePairs.Ladder.PlantSorry\n' $PKG > $DIR/Bind/Plant/sorry.lean
lake build $PKG.Bind.Plant.sorry > /tmp/gate_plant_sorry.log 2>&1; rc=$?
printf 'import %s.Bind.Plant.sorry\n#print axioms D4Packing.CasePairs.Ladder.PlantSorry.planted\n' $PKG > /tmp/gate_plant_ax.lean
if [ $rc -eq 0 ] && lake env lean /tmp/gate_plant_ax.lean 2>&1 | grep -q sorryAx; then echo "PLANT_RED sorry (builds, sorryAx caught)"; else echo "PLANT_GREEN sorry rc=$rc"; fail=1; fi
rm -rf $DIR/Bind/Plant .lake/build/lib/lean/$DIR/Bind/Plant .lake/build/ir/$DIR/Bind/Plant
cmp -s $DIR/Bind/F23_5Psd.lean /tmp/gate_psd_F23_5.lean || { echo "RESTORE_FAIL F23_5Psd"; fail=1; }
if [ $fail -eq 0 ]; then echo "GATE PASS"; else echo "GATE FAIL"; fi
