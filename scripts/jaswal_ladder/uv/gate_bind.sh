#!/bin/bash
# Gate for the ladder pair-row binding (Ladder/PairBind.lean, Ladder/Bind/F*.lean, Ladder/Bind/Beta.lean).
# Usage (atlas-lean root, elan on PATH, UV row outputs built or restored): gate_bind.sh DEP OUT
#   1. regenerate: gen_bind.py + gen_beta.py reproduce the committed modules byte for byte (sha256 listed)
#   2. build every module; #print axioms of every exported theorem shows the standard axioms only
#   3. planted errors, each in a copy under Ladder/Bind/Plant/ that must FAIL to build:
#      wrong bound, wrong ceiling, wrong cap constant, wrong row module, swapped moment sum,
#      window too large in Beta, and a sorry (which builds, so the axiom check must catch it)
# Prints GATE PASS only if every step passed. Each plant is checked to have changed the text.
set -u
DEP=$1; OUT=$2
exec > >(tee "$OUT") 2>&1
PKG=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder
DIR=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder
FILES="F22_6 F22_7 F22_8 F22_9 F23_5 F23_6 F23_7 F23_8"
fail=0
echo "head $(git rev-parse HEAD)  date $(date -u +%FT%TZ)"
echo "== 1. regenerate"
for f in $FILES Beta; do cp $DIR/Bind/$f.lean /tmp/gate_bind_$f.lean; done
python3 -I scripts/jaswal_ladder/uv/gen_bind.py "$DEP" > /dev/null
python3 -I scripts/jaswal_ladder/uv/gen_beta.py "$DEP" > /dev/null
for f in $FILES Beta; do
  if cmp -s $DIR/Bind/$f.lean /tmp/gate_bind_$f.lean; then echo "REGEN_OK $f $(sha256sum < $DIR/Bind/$f.lean | cut -c1-64)"
  else echo "REGEN_DIFF $f"; fail=1; fi
done
sha256sum $DIR/PairBind.lean | sed 's/^/SHA /'
echo "== 2. build + axioms"
lake build $PKG.PairBind $PKG.Bind.Beta $(for f in $FILES; do echo $PKG.Bind.$f; done) > /tmp/gate_bind_build.log 2>&1
rc=$?; echo "BUILD_RC=$rc"; [ $rc -eq 0 ] || { grep -m5 "error" /tmp/gate_bind_build.log; fail=1; }
AX=/tmp/gate_bind_ax.lean
{ echo "import $PKG.Bind.Beta"
  for t in rowsBoundedM_ofK rowPM_R chartsUVK_of_shift G2M_eqm momSum_eq; do echo "#print axioms D4Packing.CasePairs.Ladder.PairBind.$t"; done
  for f in $FILES; do for t in pairs charts00 charts01 charts11; do echo "#print axioms D4Packing.CasePairs.Ladder.$f.Bind.$t"; done
    echo "#print axioms D4Packing.CasePairs.Ladder.Beta.beta_$f"; done; } > $AX
lake env lean $AX > /tmp/gate_bind_ax.out 2>&1
want=$(( 5 + 8 * 5 ))
nstd=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" /tmp/gate_bind_ax.out)
nall=$(grep -c "depends on axioms" /tmp/gate_bind_ax.out)
echo "AXIOMS std=$nstd of $nall lines, want $want"
[ "$nstd" -eq "$want" ] && [ "$nall" -eq "$want" ] || { cat /tmp/gate_bind_ax.out | head; fail=1; }
echo "== 3. plants (each must fail)"
mkdir -p $DIR/Bind/Plant
plant() {  # name src-module old new [axiom]
  local name=$1 src=$2 old=$3 new=$4 ax=${5:-}
  local dst=$DIR/Bind/Plant/$name.lean
  python3 -I - "$DIR/Bind/$src.lean" "$dst" "$old" "$new" "$src" "$name" <<'EOF'
import sys
s = open(sys.argv[1]).read(); old, new = sys.argv[3], sys.argv[4]
n = s.count(old)
assert n >= 1, 'plant text not found: ' + old
s = s.replace(old, new, 1)
# rename the namespace so the copy does not clash with the original
s = s.replace('Ladder.%s.Bind\n' % sys.argv[5], 'Ladder.%s.Bind.Plant%s\n' % (sys.argv[5], sys.argv[6]))
s = s.replace('namespace D4Packing.CasePairs.Ladder.Beta\n', 'namespace D4Packing.CasePairs.Ladder.Beta.Plant%s\n' % sys.argv[6])
s = s.replace('end D4Packing.CasePairs.Ladder.Beta\n', 'end D4Packing.CasePairs.Ladder.Beta.Plant%s\n' % sys.argv[6])
open(sys.argv[2], 'w').write(s)
EOF
  if [ $? -ne 0 ]; then echo "PLANT_BROKEN $name"; fail=1; return; fi
  cmp -s $dst $DIR/Bind/$src.lean && { echo "PLANT_NOCHANGE $name"; fail=1; return; }
  lake build $PKG.Bind.Plant.$name > /tmp/gate_plant_$name.log 2>&1; local rc=$?
  if [ -n "$ax" ]; then
    echo "import $PKG.Bind.Plant.$name" > /tmp/gate_plant_ax.lean
    echo "#print axioms $ax" >> /tmp/gate_plant_ax.lean
    if [ $rc -eq 0 ] && lake env lean /tmp/gate_plant_ax.lean 2>&1 | grep -q sorryAx; then echo "PLANT_RED $name (builds, sorryAx caught)"
    else echo "PLANT_GREEN $name rc=$rc"; fail=1; fi
  else
    if [ $rc -ne 0 ] && grep -q "error" /tmp/gate_plant_$name.log; then echo "PLANT_RED $name ($(grep -m1 -o 'error: [^:]*:[0-9]*' /tmp/gate_plant_$name.log | sed 's|.*/||'))"
    else echo "PLANT_GREEN $name rc=$rc"; fail=1; fi
  fi
}
# wrong bound: the row is tied to upP + 1
plant bound F22_6 "theorem lists00 : ListsOKL UV.N22m6_p00.row0.q.toNat (LpQ (0, 0))" "theorem lists00 : ListsOKL UV.N22m6_p00.row0.q.toNat (LpQ (0, 0) + 1)"
# wrong ceiling: upper_cos[0][0] one unit (1e-6) lower
plant ceiling F22_7 "def kapF : List (List ℤ) := [[553001," "def kapF : List (List ℤ) := [[553000,"
# wrong cap constant b[1][1]
plant capb F23_5 "theorem bF_eq : bF = [[500000, 528812], [528812, 553000]]" "theorem bF_eq : bF = [[500000, 528812], [528812, 553001]]"
# pair (0,1) tied to the row module of pair (1,1)
plant row F23_8 "(rowWm tabM.fdm (tab.rowData ubar (0, 1)).c 0 1 ((tabM.moms.map fun m => momAd m 0 1).sum)
      ((tabM.moms.map fun m => momAd m 1 0).sum)) UV.N23m8_p01.row0" "(rowWm tabM.fdm (tab.rowData ubar (0, 1)).c 0 1 ((tabM.moms.map fun m => momAd m 0 1).sum)
      ((tabM.moms.map fun m => momAd m 1 0).sum)) UV.N23m8_p11.row0"
# moment sum of the wrong class (mean mode with moments). Note: squares moments give A_pq - d_p that depends on p
# only, so (1,0) -> (1,1) is NOT a defect (same value); the plant moves the first class 1 -> 0.
plant moment F22_6 "((tabM.moms.map fun m => momAd m 1 0).sum)) UV.N22m6_p01.row0" "((tabM.moms.map fun m => momAd m 0 0).sum)) UV.N22m6_p01.row0"
# discount file: wrong bound on (1,1)
plant discbound F22_9 "theorem lists11 : ListsOKL UV.N22m9_p11.row0.q.toNat (LpQ (1, 1))" "theorem lists11 : ListsOKL UV.N22m9_p11.row0.q.toNat (LpQ (1, 1) - 1)"
# Beta: window v_1 = 2.501 > 2.500 (N22 m7, where kap(v_1, v_1) = upper_cos exactly)
plant window Beta "capGen (f2 2.11525 2.500) (kapA aStd) (slopeW aStd (f2 2.11525 2.500) (chordD aStd (f2 2.11525 2.500)" "capGen (f2 2.11525 2.501) (kapA aStd) (slopeW aStd (f2 2.11525 2.501) (chordD aStd (f2 2.11525 2.501)"
# sorry: builds, the axiom check must see it
plant sorry F22_8 "theorem pairs {ι" "theorem planted : (1 : ℕ) = 2 := by sorry

theorem pairs {ι" "D4Packing.CasePairs.Ladder.F22_8.Bind.Plantsorry.planted"
rm -rf $DIR/Bind/Plant .lake/build/lib/lean/$DIR/Bind/Plant .lake/build/ir/$DIR/Bind/Plant
if [ $fail -eq 0 ]; then echo "GATE PASS"; else echo "GATE FAIL"; fi
