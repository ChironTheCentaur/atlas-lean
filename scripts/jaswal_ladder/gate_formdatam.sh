#!/bin/bash
# Part A gate: gen_data --formdatam self-check (10 files) + its planted selftest; the Lean DataM modules build;
# axioms of the new theorems are the standard three (grep, not exit code); planted Lean defects go red.
# usage: gate.sh ATLAS DEP     (prints GATE PASS / GATE FAIL; every verdict from a grep or a diff)
ATLAS=$1; DEP=$2; export PATH=$HOME/.elan/bin:$PATH; cd $ATLAS; G=scripts/jaswal_ladder
L=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder; P=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder
T=$(mktemp -d); bad=0; FILES="22_6 22_7 22_8 22_9 23_3 23_4 23_5 23_6 23_7 23_8"
echo "atlas HEAD $(git rev-parse HEAD)"; echo "deposit zip sha $(sha256sum $DEP/../../sphere-packing-dimension-4-data.zip 2>/dev/null | cut -c1-16)"
# 1. regenerate every DataM module; bytes must equal the committed ones, and the self-check must pass
for f in $FILES; do N=${f%_*}; m=${f#*_}
  python3 -I $G/gen_data.py $DEP/checker/marked $DEP/certificates/ladders/N$N/m$m.json $G/sideconds_lad.json $N $m \
    $T/F$f.lean F$f --formdatam > $T/F$f.log 2>&1
  ok=$(grep -c "SELF-CHECK OK (FormDataM" $T/F$f.log); same=$(cmp -s $T/F$f.lean $L/DataM/F$f.lean && echo 1 || echo 0)
  echo "gen F$f selfcheck=$ok bytes_equal_committed=$same sha=$(sha256sum $L/DataM/F$f.lean | cut -c1-16)"
  [ "$ok" = 1 ] && [ "$same" = 1 ] || bad=1
done
bash $G/selftest_formdatam.sh $DEP > $T/st.log 2>&1; grep -q '^SELFTEST_FORMDATAM_OK$' $T/st.log && echo "gen selftest OK (8 plants red, 3 controls green)" || { echo "gen selftest BAD"; cat $T/st.log; bad=1; }
# 2. build
mods="$P.FileDataM"; for f in $FILES; do mods="$mods $P.DataM.F$f"; done
lake build $mods > $T/build.log 2>&1; grep -q "^Build completed successfully" $T/build.log && echo "lean build OK" || { echo "lean build FAILED"; grep -A5 "^error" $T/build.log | head -40; bad=1; }
# 3. axioms (grep the output)
{ echo "import $P.FileDataM"; for f in $FILES; do echo "import $P.DataM.F$f"; done
  echo "#print axioms D4Packing.CasePairs.Ladder.MomTab.nonneg"; echo "#print axioms D4Packing.CasePairs.Ladder.FileTabM.moms_nonneg"
  for f in $FILES; do echo "#print axioms D4Packing.CasePairs.Ladder.F$f.momsOK"; done; } > $T/Ax.lean
lake env lean $T/Ax.lean > $T/ax.out 2>&1
n=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" $T/ax.out); s=$(grep -c sorryAx $T/ax.out)
echo "axioms: $n/12 standard, sorryAx lines $s"; [ "$n" = 12 ] && [ "$s" = 0 ] || { cat $T/ax.out; bad=1; }
# 4. planted Lean defects: each must go red
plant() { # $1 name  $2 old  $3 new (first match after "def tabM", python str.replace)  $4 file  $5 module
  cp $4 $4.bak
  python3 -I -c "import sys; p,o,n=sys.argv[1:4]; s=open(p).read(); i=s.index('def tabM'); assert o in s[i:], 'plant text not found'; open(p,'w').write(s[:i]+s[i:].replace(o,n,1))" "$4" "$2" "$3" || { echo "plant $1 NOT APPLIED"; bad=1; }
  cmp -s $4 $4.bak && { echo "plant $1 changed nothing"; bad=1; }
  lake build $5 > $T/p.log 2>&1; red=$(grep -c "^error" $T/p.log); mv $4.bak $4
  echo "plant $1: errors=$red"; [ "$red" -ge 1 ] || bad=1; }
plant negweight ".spreadVar (0 : Fin 2) (" ".spreadVar (0 : Fin 2) (-" $L/DataM/F23_3.lean $P.DataM.F23_3
plant mass_det "((-844198415324766200834040772238558912598507520) : ℚ)" "((-8441984153247662008340407722385589125985075200) : ℚ)" $L/DataM/F23_3.lean $P.DataM.F23_3
plant clipcap "((101429 : ℤ) / (250000 : ℤ) : ℚ)" "((101428 : ℤ) / (250000 : ℤ) : ℚ)" $L/DataM/F23_3.lean $P.DataM.F23_3
plant square_neg ".square (0 : Fin 2) (" ".square (0 : Fin 2) (-" $L/DataM/F22_6.lean $P.DataM.F22_6
# sorry plant: the axiom audit must see sorryAx
cp $L/FileDataM.lean $L/FileDataM.lean.bak
sed -i '0,/    exact ClassPoly2.square_nonneg S r hm a u/s//    sorry/' $L/FileDataM.lean
lake build $P.FileDataM > $T/p.log 2>&1; echo "#print axioms D4Packing.CasePairs.Ladder.MomTab.nonneg" | sed "1i import $P.FileDataM" > $T/Ax2.lean
lake env lean $T/Ax2.lean > $T/ax2.out 2>&1; sa=$(grep -c sorryAx $T/ax2.out); mv $L/FileDataM.lean.bak $L/FileDataM.lean
lake build $P.FileDataM > /dev/null 2>&1
echo "plant sorry: sorryAx seen=$sa"; [ "$sa" -ge 1 ] || bad=1
rm -rf $T; [ $bad = 0 ] && echo "GATE PASS" || { echo "GATE FAIL"; exit 1; }
