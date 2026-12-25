#!/bin/bash
# Self-test of the u*v pair-chart engine and generator: the controls must pass and every plant must
# fail. Prints SELFTEST_UV_OK only if all do. Run from the atlas-lean root after
# `lake build MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVKernel`.
set -u
export PATH=$HOME/.elan/bin:$PATH
G=scripts/jaswal_ladder/uv/uv_charts.py; EX=scripts/jaswal_ladder/uv/examples
D=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/UV
NS=D4Packing.CasePairs.Ladder.UV
T=$(mktemp -d); bad=0
say() { echo "$1"; }
# --- controls: the committed examples regenerate byte for byte, build, and use standard axioms
python3 $G $EX/Toy.json $T/Toy.lean --ns $NS > /dev/null || { say "CONTROL FAIL gen Toy"; bad=1; }
python3 $G $EX/ToyR.json $T/ToyR.lean --ns $NS --round 12 > /dev/null 2>&1 || { say "CONTROL FAIL gen ToyR"; bad=1; }
cmp -s $T/Toy.lean $D/Toy.lean || { say "CONTROL FAIL Toy.lean differs from the generator"; bad=1; }
cmp -s $T/ToyR.lean $D/ToyR.lean || { say "CONTROL FAIL ToyR.lean differs from the generator"; bad=1; }
for m in Toy ToyR; do
  cp $D/$m.lean $T/$m.ax.lean
  th=charts; [ $m = ToyR ] && th=charts0
  printf '\n#print axioms %s.%s.%s\n' $NS $m $th >> $T/$m.ax.lean
  cp $T/$m.ax.lean $D/${m}Ax.lean; sed -i "s/namespace $NS.$m/namespace $NS.${m}Ax/;s/^end $NS.$m/end $NS.${m}Ax/;s/#print axioms $NS.$m./#print axioms $NS.${m}Ax./" $D/${m}Ax.lean
  out=$(lake env lean $D/${m}Ax.lean 2>&1); rm -f $D/${m}Ax.lean
  if echo "$out" | grep -q "error"; then say "CONTROL FAIL $m does not build"; bad=1; fi
  echo "$out" | grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || { say "CONTROL FAIL $m axioms: $out"; bad=1; }
  echo "$out" | grep -q sorryAx && { say "CONTROL FAIL $m sorryAx"; bad=1; }
  say "control $m: builds, standard axioms"
done
# --- generator plant: a row that is false (L below the row's maximum) must give UV_FAIL
sed 's/"L": 0/"L": "-3\/2"/' $EX/Toy.json > $T/bad.json
cmp -s $T/bad.json $EX/Toy.json && { say "PLANT NOOP L"; bad=1; }
if python3 $G $T/bad.json $T/bad.lean --fmax 8 2>/dev/null | grep -q UV_FAIL; then say "plant L=-3/2: UV_FAIL (red)"; else say "PLANT GREEN L=-3/2"; bad=1; fi
# --- kernel plants on the generated modules: each must give at least one error
plant() { # file sed-expression label
  sed "$2" $D/$1.lean > $T/p.lean
  if cmp -s $T/p.lean $D/$1.lean; then say "PLANT NOOP $3"; bad=1; return; fi
  cp $T/p.lean $D/Plant.lean; sed -i "s/namespace $NS.$1\$/namespace $NS.Plant/;s/^end $NS.$1\$/end $NS.Plant/" $D/Plant.lean
  n=$(lake env lean $D/Plant.lean 2>&1 | grep -c "error"); rm -f $D/Plant.lean
  if [ "$n" -ge 1 ]; then say "plant $3: errors=$n (red)"; else say "PLANT GREEN $3"; bad=1; fi
}
plant Toy 's/^  Lz := 0$/  Lz := -12/' "bound below the row (Lz -12)"
plant Toy 's/⟨1, 3, 1, 0⟩\]/⟨1, 2, 1, 0⟩]/' "strips stop short of h1"
plant Toy 's/^  \[⟨0, 1, 1, 0⟩,/  [⟨0, 1, 2, 0⟩,/' "kind 2 on a strip with points under the ceiling"
plant ToyR '0,/^  A := \[(-2000000000015000000000007)/s//  A := [(-1000000000015000000000007)/' "true row changed beyond the rounding margin"
plant ToyR 's/^  Lz := (-1)$/  Lz := 0/' "rounded bound raised past the rounding margin"
rm -rf $T
[ $bad = 0 ] && echo SELFTEST_UV_OK || echo SELFTEST_UV_FAIL
