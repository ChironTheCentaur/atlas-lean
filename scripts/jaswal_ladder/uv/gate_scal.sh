#!/bin/bash
# Gate for the ladder one-point conditions (Ladder/Scalars.lean, Ladder/Bind/F*Scalars.lean).
# Usage (atlas-lean root, elan on PATH, Ladder/Bind/F* built or restored): gate_scal.sh OUT
#   1. regenerate: gen_scal.py reproduces the 8 committed modules byte for byte (sha256 listed)
#   2. build every module; #print axioms of every exported theorem shows the standard axioms only
#   3. planted errors under Ladder/Bind/Plant/, each a decide +kernel of scalarsOKL on altered data
#      that must FAIL: wrong mark bound, discount dropped, a moment dropped, class sizes swapped,
#      a triple bound raised by the margin + 1, the discount sign flipped in a copy of the generic check,
#      and a sorry (which builds, so the axiom check must catch it). A plant counts as red only if "check = true"
#      fails with one decide error and its twin "check = false" builds. Two controls must BUILD: the unaltered
#      check in plant form, and the triple bound raised by the margin - 1 (the check is sharp, not vacuous).
# Prints GATE PASS only if every step passed.
set -u
OUT=$1
exec > >(tee "$OUT") 2>&1
PKG=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder
DIR=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder
FILES="F22_6 F22_7 F22_8 F22_9 F23_5 F23_6 F23_7 F23_8"
fail=0
echo "head $(git rev-parse HEAD)  date $(date -u +%FT%TZ)"
echo "== 1. regenerate"
for f in $FILES; do cp $DIR/Bind/${f}Scalars.lean /tmp/gate_scal_$f.lean; done
python3 -I scripts/jaswal_ladder/uv/gen_scal.py > /dev/null
for f in $FILES; do
  if cmp -s $DIR/Bind/${f}Scalars.lean /tmp/gate_scal_$f.lean; then echo "REGEN_OK $f $(sha256sum < $DIR/Bind/${f}Scalars.lean | cut -c1-64)"
  else echo "REGEN_DIFF $f"; fail=1; fi
done
sha256sum $DIR/Scalars.lean | sed 's/^/SHA /'
echo "== 2. build + axioms"
lake build $PKG.Scalars $(for f in $FILES; do echo $PKG.Bind.${f}Scalars; done) > /tmp/gate_scal_build.log 2>&1
rc=$?; echo "BUILD_RC=$rc"; [ $rc -eq 0 ] || { grep -m5 "error" /tmp/gate_scal_build.log; fail=1; }
AX=/tmp/gate_scal_ax.lean
{ for f in $FILES; do echo "import $PKG.Bind.${f}Scalars"; done
  for t in scalarsL_of G1M_eq c0_eq g1c_eq momE_eq momBD_eq momC0_eq; do echo "#print axioms D4Packing.CasePairs.Ladder.LScal.$t"; done
  for f in $FILES; do for t in ok scalars Lp_eq; do echo "#print axioms D4Packing.CasePairs.Ladder.$f.Scal.$t"; done; done; } > $AX
lake env lean $AX > /tmp/gate_scal_ax.out 2>&1
want=$(( 7 + 8 * 3 ))
nstd=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" /tmp/gate_scal_ax.out)
nall=$(grep -c "depends on axioms" /tmp/gate_scal_ax.out)
echo "AXIOMS std=$nstd of $nall lines, want $want"
[ "$nstd" -eq "$want" ] && [ "$nall" -eq "$want" ] || { head /tmp/gate_scal_ax.out; fail=1; }
echo "== 3. plants"
mkdir -p $DIR/Bind/Plant
# mk NAME FILE IMPORTS OPENS BODY : a plant module in its own namespace
mk() {
  printf 'module\n\n%s\n\n@[expose] public section\n\nnamespace D4Packing.CasePairs.Ladder.%s.ScalPlant%s\nopen %s\n\n%s\n\nend D4Packing.CasePairs.Ladder.%s.ScalPlant%s\n' \
    "$3" "$2" "$1" "$4" "$5" "$2" "$1" > $DIR/Bind/Plant/$1.lean
  lake build $PKG.Bind.Plant.$1 > /tmp/gate_plant_$1.log 2>&1
}
# plant NAME FILE CHECK [IMPORTS] [OPENS] [PRE]: CHECK is a scalarsOKL term on altered data. The plant is red only if
#   "CHECK = true" fails to build with decide errors only, and the twin "CHECK = false" builds (the check really
#   evaluates to false on the planted data, rather than failing for another reason).
plant() {
  local name=$1 f=$2 chk=$3 imp=${4:-public import $PKG.Bind.${2}Scalars} op=${5:-D4Packing.CasePairs.Ladder D4Packing.CasePairs.Ladder.LScal} pre=${6:-}
  mk ${name}T $f "$imp" "$op" "$pre
theorem planted : $chk = true := by decide +kernel"; local rt=$?
  mk ${name}F $f "$imp" "$op" "$pre
theorem planted : $chk = false := by decide +kernel"; local rf=$?
  local nerr=$(grep -c "^error: .*\.lean:" /tmp/gate_plant_${name}T.log) ndec=$(grep -c "^error: .*\.lean:[0-9]*:[0-9]*: Tactic \`decide\`" /tmp/gate_plant_${name}T.log)
  if [ $rt -ne 0 ] && [ $nerr -eq 1 ] && [ $ndec -eq 1 ] && [ $rf -eq 0 ]; then echo "PLANT_RED $name (check = true: decide fails; check = false: builds)"
  else echo "PLANT_BAD $name rt=$rt errors=$nerr decide_errors=$ndec twin_rc=$rf"; grep -m3 "^error" /tmp/gate_plant_${name}T.log /tmp/gate_plant_${name}F.log; fail=1; fi
}
# control: the unaltered check, written the same way, builds
mk ctl F22_6 "public import $PKG.Bind.F22_6Scalars" "D4Packing.CasePairs.Ladder D4Packing.CasePairs.Ladder.LScal" \
  "theorem planted : scalarsOKL tabM ubar upP upT = true := by decide +kernel" \
  && echo "CONTROL_GREEN ctl (unaltered check builds in plant form)" || { echo "CONTROL_RED ctl"; fail=1; }
# wrong mark bound: ū_0 raised by 10⁻⁶
plant ubar F22_6 "scalarsOKL tabM (fun r => ubar r + if r = 0 then 1/1000000 else 0) upP upT"
# discount dropped (file read in the mean mode)
plant mode F22_9 "scalarsOKL { tabM with mode := .mean } ubar upP upT"
# a moment dropped
plant moment F23_5 "scalarsOKL { tabM with moms := tabM.moms.tail } ubar upP upT"
# class sizes swapped
plant sizes F22_7 "scalarsOKL { tabM with tab := { tab with n := tab.n.reverse } } ubar upP upT"
# triple bound raised by the margin + 1 (red); by the margin - 1 it must still hold (control: the check is sharp)
MG='(-(cC tabM ubar + (upP.sum : ℚ) + (upT.sum : ℚ))).ceil'
plant tbound F23_8 "scalarsOKL tabM ubar upP upT'" "" "" "def upT' : List ℤ := match upT with | x :: xs => (x + $MG + 1) :: xs | [] => []"
mk tctl F23_8 "public import $PKG.Bind.F23_8Scalars" "D4Packing.CasePairs.Ladder D4Packing.CasePairs.Ladder.LScal" \
  "def upT' : List ℤ := match upT with | x :: xs => (x + $MG - 1) :: xs | [] => []
theorem planted : scalarsOKL tabM ubar upP upT' = true := by decide +kernel" \
  && echo "CONTROL_GREEN tctl (margin - 1 still passes)" || { echo "CONTROL_RED tctl"; fail=1; }
# discount sign flipped in a copy of the generic check (definitions only), run on the discount file
python3 -I - $DIR/Scalars.lean $DIR/Bind/Plant/ScalSign.lean <<'EOF2'
import sys
s = open(sys.argv[1]).read()
old = '| .disc δ => -(((δ.getD (k - 1) []).getD q 0) * (T.tab.fd.Vq k q q : ℚ))'
assert s.count(old) == 1
s = s.replace(old, '| .disc δ => (((δ.getD (k - 1) []).getD q 0) * (T.tab.fd.Vq k q q : ℚ))')
# keep the definitions only (the proofs about g1cQ no longer hold for the flipped sign)
s = s[:s.index('theorem g1c_eq')] + s[s.index('/-- **The one-point conditions of a ladder file'):s.index('/-- **The consequences')] \
    + 'end D4Packing.CasePairs.Ladder.LScal\n'
s = s.replace('Ladder.LScal\n', 'Ladder.LScalSign\n')
open(sys.argv[2], 'w').write(s)
EOF2
lake build $PKG.Bind.Plant.ScalSign > /tmp/gate_plant_ScalSign.log 2>&1 || { echo "PLANT_BROKEN sign (copy does not build)"; fail=1; }
plant sign F22_9 "LScalSign.scalarsOKL tabM ubar upP upT" "public import $PKG.Bind.Plant.ScalSign
public import $PKG.DataM.F22_9" "D4Packing.CasePairs.Ladder"
# sorry: builds, the axiom check must see it
mk sorry F23_6 "public import $PKG.Bind.F23_6Scalars" "D4Packing.CasePairs.Ladder" "theorem planted : (1 : ℕ) = 2 := by sorry"; rc=$?
echo "import $PKG.Bind.Plant.sorry" > /tmp/gate_plant_ax.lean
echo "#print axioms D4Packing.CasePairs.Ladder.F23_6.ScalPlantsorry.planted" >> /tmp/gate_plant_ax.lean
if [ $rc -eq 0 ] && lake env lean /tmp/gate_plant_ax.lean 2>&1 | grep -q sorryAx; then echo "PLANT_RED sorry (builds, sorryAx caught)"
else echo "PLANT_BAD sorry rc=$rc"; fail=1; fi
rm -rf $DIR/Bind/Plant .lake/build/lib/lean/$DIR/Bind/Plant .lake/build/ir/$DIR/Bind/Plant
if [ $fail -eq 0 ]; then echo "GATE PASS"; else echo "GATE FAIL"; fi
