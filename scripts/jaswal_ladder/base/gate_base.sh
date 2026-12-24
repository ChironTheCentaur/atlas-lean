#!/bin/bash
# Gate for the base-form ladder files (N21 m5..m9, N22 m3..m5), the N23 cut files (m3, m4), the cosine ceilings and the
# capstone wiring:
# Ladder/{BaseAssembly,RootBRows,TripleK,CoverPieces,FieldsBase,Capstone}.lean and Ladder/Bind/F{21_*,22_3,22_4,22_5}{Pairs,Psd,Scalars,Cert}.lean,
# Ladder/AssemblyS.lean, MarkedBound/Bridge/ChartsUVSum.lean, Ladder/{DataX,Bind,UV} of 23-3 and 23-4.
# Usage (atlas-lean root, elan on PATH, those modules built): gate_base.sh OUT DEP     (DEP = the deposit tree)
#   1. regenerate: gen_cert_base.py, gen_psd.py --base and gen_pairs_base.py reproduce the committed modules byte for byte
#   2. build Ladder.Capstone; #print axioms of every exported theorem shows the standard axioms only
#   3. plants (each in Ladder/Bind/Plant/), each must fail; a kernel check that is planted false also has its
#      `= false` twin, which must build (a check that does not reduce at all would fail both ways)
# Prints GATE PASS only if every step passed.
set -u
OUT=$1; DEP=$2
exec > >(tee "$OUT") 2>&1
ROOTPK=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs
PKG=$ROOTPK.Ladder
DIR=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder
FILES="F21_5 F21_6 F21_7 F21_8 F21_9 F22_3 F22_4 F22_5"
CUT="F23_3 F23_4"; CUTM="DataX/F23_3 DataX/F23_4 Bind/F23_3 Bind/F23_4 Bind/F23_3Scalars Bind/F23_4Scalars Bind/F23_3Cert Bind/F23_4Cert Bind/F23_3Psd Bind/F23_4Psd Bind/BetaCut"
T=$(mktemp -d); fail=0
echo "head $(git rev-parse HEAD)  dirty $(git status --porcelain -uno | wc -l)  date $(date -u +%FT%TZ)"
echo "== 1. regenerate"
for f in $FILES; do for k in Pairs Psd Scalars Cert; do cp $DIR/Bind/$f$k.lean $T/$f$k.lean; done; done
python3 -I scripts/jaswal_ladder/base/gen_cert_base.py > /dev/null || { echo GEN_FAIL cert; fail=1; }
mkdir -p $T/cut/DataX $T/cut/Bind $T/uv $T/rows; for x in $CUTM; do cp $DIR/$x.lean $T/cut/$x.lean; done
for m in 3 4; do python3 -I scripts/jaswal_ladder/uv/export_ladder_rows.py $DEP 23 $m $T/rows > /dev/null || { echo GEN_FAIL rows $m; fail=1; }
  for p in 00 01 11; do n=N23m${m}_p$p; cp -r $DIR/UV/$n $DIR/UV/$n.lean $T/uv/; S=; case $n in N23m3_p01|N23m3_p11) S=--sum;; N23m4_p01) S=--flat;; esac
    python3 -I scripts/jaswal_ladder/uv/uv_charts.py $T/rows/$n.json $DIR/UV/$n.lean --ns D4Packing.CasePairs.Ladder.UV --round 64 --split $S > $T/uv_$n.log 2>&1 || { echo GEN_FAIL uv $n; fail=1; }
    if cmp -s $DIR/UV/$n.lean $T/uv/$n.lean && diff -rq $DIR/UV/$n $T/uv/$n > /dev/null; then echo "REGEN_OK UV/$n $(cat $DIR/UV/$n/*.lean $DIR/UV/$n.lean | sha256sum | cut -c1-64)"; else echo "REGEN_DIFF UV/$n"; fail=1; fi
  done; done
python3 -I scripts/jaswal_ladder/uv/gen_cut23.py $DEP > /dev/null || { echo GEN_FAIL cut23; fail=1; }
python3 -I scripts/jaswal_ladder/psd/gen_psd.py --base $FILES $CUT > $T/psd.log 2>&1 || { echo GEN_FAIL psd; fail=1; }
printf '%s\n' $FILES | xargs -P 3 -I{} sh -c "python3 -I scripts/jaswal_ladder/base/gen_pairs_base.py {} > $T/pairs_{}.log 2>&1 || echo GEN_FAIL pairs {}" | tee $T/pf
[ -s $T/pf ] && fail=1
for f in $FILES; do for k in Pairs Psd Scalars Cert; do
  if cmp -s $DIR/Bind/$f$k.lean $T/$f$k.lean; then echo "REGEN_OK $f$k $(sha256sum < $DIR/Bind/$f$k.lean | cut -c1-64)"
  else echo "REGEN_DIFF $f$k"; fail=1; fi
done; done
for x in $CUTM; do if cmp -s $DIR/$x.lean $T/cut/$x.lean; then echo "REGEN_OK $x $(sha256sum < $DIR/$x.lean | cut -c1-64)"; else echo "REGEN_DIFF $x"; fail=1; fi; done
sha256sum MathlibExt/Geometry/SpherePackingDimensionFour/MarkedBound/Bridge/ChartsUVSum.lean $DIR/AssemblyS.lean $DIR/BaseAssembly.lean $DIR/RootBRows.lean $DIR/TripleK.lean $DIR/CoverPieces.lean $DIR/Assembly.lean $DIR/FieldsBase.lean $DIR/Capstone.lean | sed 's/^/SHA /'
echo "== 2. build + axioms"
lake build $PKG.Capstone > $T/build.log 2>&1
rc=$?; echo "BUILD_RC=$rc"; [ $rc -eq 0 ] || { grep -m5 "error" $T/build.log; fail=1; }
AX=$T/ax.lean; NS=D4Packing.CasePairs.Ladder
{ echo "import $PKG.Capstone"
  for t in LBase.triples_of_charts LBase.markedData_base LRootB.G2R_eq LRootB.rowPB_eq LRootB.rowFactsB LRootB.rowsBounded_boundB \
           LRootB.markedData_baseB CoverPieces.chk CoverPieces.charts TripleK.triplesK_of_charts TripleK.TripleBoundK.of_tripleBound TripleK.rowsBoundedM_ofBK LAsm.markedData_ladder; do echo "#print axioms $NS.$t"; done
  for f in $FILES; do for t in Pairs.pair_0_0 Pairs.pair_0_1 Pairs.pair_1_1 Psd.psdQ Psd.psdF Scal.ok Cert.hβ Cert.pairs Cert.cert; do echo "#print axioms $NS.$f.$t"; done; done
  echo "#print axioms $NS.F22_5.Scal.neg"
  for f in $CUT; do for t in momsOK Bind.pairs Scal.ok Cert.cert; do echo "#print axioms $NS.$f.$t"; done; done
  for t in pair_le_uvS PairBoundS.of_chartsUVK; do echo "#print axioms D4Packing.MarkedBridge.Charts.$t"; done
  for t in pairBoundS_of pairBoundS_of_round; do echo "#print axioms D4Packing.MarkedBridge.UVK.UVRow.$t"; done
  for n in N23m3_p00 N23m3_p01 N23m3_p11 N23m4_p00 N23m4_p01 N23m4_p11; do echo "#print axioms $NS.UV.$n.charts0"; done
  for t in boundS_of_shift triplesK_withShare rowsBoundedM_ofBS markedData_ladderS; do echo "#print axioms $NS.LAsm.$t"; done
  for t in certLadder21F_of_triples cert22F_of_triples cut23_of_triples; do echo "#print axioms $NS.FieldsBase.$t"; done
  for t in ladder21 ladder22 steps22 steps23; do echo "#print axioms $NS.Capstone.LadderInputs.$t"; done
  echo "#print axioms $NS.Capstone.thm_cases_of_ladder_triples"; } > $AX
# one line per theorem: lean wraps the axiom list after a long name
lake env lean $AX 2>&1 | python3 -I -c 'import re, sys; print(re.sub(r"\n\s+", " ", sys.stdin.read()), end="")' > $T/ax.out
want=$(grep -c '^#print axioms' $AX)
STD='(propext|Classical\.choice|Quot\.sound)'   # any subset of the three standard axioms
nstd=$(grep -cE "depends on axioms: \[$STD(, $STD)*\]$|does not depend on any axioms$" $T/ax.out)
echo "AXIOMS std=$nstd, want $want"
[ "$nstd" -eq "$want" ] || { grep -vE "depends on axioms: \[$STD(, $STD)*\]$|does not depend on any axioms$" $T/ax.out | head; fail=1; }
echo "== 3. plants (each must fail)"
PD=$DIR/Bind/Plant; mkdir -p $PD
red() { lake build $PKG.Bind.Plant.$1 > $T/plant_$1.log 2>&1; local rc=$?
  if [ $rc -ne 0 ] && grep -q "^error: MathlibExt.*Plant/$1.lean" $T/plant_$1.log; then echo "PLANT_RED $1 ($(grep -m1 "^error: MathlibExt" $T/plant_$1.log | sed 's|.*/||' | cut -c1-120))"
  else echo "PLANT_GREEN $1 rc=$rc"; fail=1; fi; }
green() { if lake build $PKG.Bind.Plant.$1 > $T/plant_$1.log 2>&1; then echo "TWIN_GREEN $1"; else echo "TWIN_RED $1"; grep -m3 "^error" $T/plant_$1.log; fail=1; fi; }
# a planted copy of a module: text old -> new, own namespace
copy() { python3 -I - "$DIR/$2.lean" "$PD/$1.lean" "$3" "$4" "$1" <<'EOF'
import sys, re
s = open(sys.argv[1]).read(); old, new, name = sys.argv[3], sys.argv[4], sys.argv[5]
assert s.count(old) >= 1, 'plant text not found: ' + old
s = s.replace(old, new, 1); ns = re.search(r'^namespace (\S+)$', s, re.M).group(1)
s = s.replace('namespace %s\n' % ns, 'namespace %s.Plant%s\n' % (ns, name)).replace('end %s\n' % ns, 'end %s.Plant%s\n' % (ns, name))
open(sys.argv[2], 'w').write(s)
EOF
  [ $? -eq 0 ] || { echo "PLANT_BROKEN $1"; fail=1; }; }
# a decided statement planted false, with its twin: check NAME FILE EXPR
check() { for tw in T F; do v=$([ $tw = T ] && echo true || echo false)
  printf 'module\n\npublic import %s.Bind.%sCert\n\n@[expose] public section\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace D4Packing.CasePairs.Ladder.%s.Plant%s%s\nopen D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ladder D4Packing.MarkedBridge\n\ntheorem planted : %s = %s := by decide +kernel\n\nend D4Packing.CasePairs.Ladder.%s.Plant%s%s\n' \
    $PKG $2 $2 $1 $tw "$3" $v $2 $1 $tw > $PD/$1$tw.lean; done
  red $1T; green $1F; }
P01='((0 : Fin 2), (1 : Fin 2))'
# the row of 21-6 with one coefficient of the forms changed is not the encoded row (here: ubar_0 + 1/1000)
check row F21_6 "decide (rowZ tab.fd (tab.rowData (fun r => ubar r + if r = 0 then 1/1000 else 0) $P01) 0 1 Pairs.rz_0_1.q.toNat Pairs.lz_0_1 = Pairs.rz_0_1)"
# the forms (b) of 22-5 left out: not the encoded row
check rootb F22_5 "decide (rowZ tab.fd (tab.rowData ubar $P01) 0 1 Pairs.rz_0_1.q.toNat Pairs.lz_0_1 = Pairs.rz_0_1)"
# a pair bound pushed below the row: the cover check of 22-5 (1, 1) must reject it
check cover F22_5 "coverChk (chartQ { Pairs.rz_1_1 with Lz := -(Pairs.rz_1_1.A.map Int.natAbs).sum - 1 } [-(1000000 ^ 2), (Pairs.rz_1_1.q * 0 + 1000000 ^ 2)] (1000000 ^ 2) 30 1000000 [0] [0]) (Pairs.cv_1_1.v false false)"
# one-point conditions with another lambda sign of ū; and C + Σ L < 0 with one triple bound raised by -C
check scal F21_5 "tab.scalarsOK (fun r => ubar r + 1/1000) (LBase.cCB tab ubar) upP upT"
check neg F22_5 "LRootB.negOK tab Pairs.rb ubar upP (upT.map fun x => x + (upP.map Int.natAbs).sum + (upT.map Int.natAbs).sum + (LRootB.cCX tab Pairs.rb ubar).num.natAbs)"
# 23-3: the edge a + b = 1 and a strip ending on it, with the bound of the row pushed below its values
LOW='{ UV.N23m3_p11.row with Lz := -(UV.N23m3_p11.row.A.map Int.natAbs).sum - (UV.N23m3_p11.row.W.map Int.natAbs).sum }'
check edge F23_3 "UV.N23m3_p11.kE.all fun p => D4Packing.Scalar.chk2 p.f true (UVK.UVRow.edgePoly $LOW p)"
check strip3 F23_3 "UV.N23m3_p11.strips.all fun p => UVK.UVRow.stripOKS $LOW p"
# 23-3: the corner (h1, h2) of the mark box, outside a + b <= 1: the box test must reject the row there
check corner F23_3 "UV.N23m3_p11.row.cornerOK UV.N23m3_p11.row.H1 UV.N23m3_p11.row.H2 [⟨-(UV.N23m3_p11.row.E ^ 2), UV.N23m3_p11.row.cornerY UV.N23m3_p11.row.H1 UV.N23m3_p11.row.H2 + UV.N23m3_p11.row.E ^ 2, 0, 2⟩]"
# 23-3 with the base-form shares of Data/F23_3: the one-point conditions fail
check share F23_3 "decide (LScal.scalarsOKL { tabM with tab := tab } ubar upP upT = true)"
# the side theorem of the next rung (wrong window, sigma and mark bounds)
copy side Bind/F21_6Cert "  sideL21_1.certF" "  sideL21_2.certF"; red side
# the named input under ceilings lowered by 1/10 (a weaker input) must not give the file's certificate
copy ceil Bind/F22_8Cert "Tab.bQ Tab.wQ Tab.kapQ" "Tab.bQ Tab.wQ (fun r s => Tab.kapQ r s - 1 / 10)"; red ceil
# the named input with a bound one unit off
copy tbound Bind/F22_4Cert "LBase.Triples tab ubar upT" "LBase.Triples tab ubar (upT.map (· + 1))"; red tbound
# two rungs of the field swapped
copy swap FieldsBase "  · exact F21_6.Cert.cert t6
  · exact F21_7.Cert.cert t7" "  · exact F21_7.Cert.cert t7
  · exact F21_6.Cert.cert t6"; red swap
# sorry: builds, the axiom check must see it
printf 'module\n\npublic import %s.Capstone\n\n@[expose] public section\n\nnamespace D4Packing.CasePairs.Ladder.PlantSorry\n\ntheorem planted : Capstone.LadderInputs := by sorry\n\nend D4Packing.CasePairs.Ladder.PlantSorry\n' $PKG > $PD/sorry.lean
lake build $PKG.Bind.Plant.sorry > $T/plant_sorry.log 2>&1; rc=$?
printf 'import %s.Bind.Plant.sorry\n#print axioms D4Packing.CasePairs.Ladder.PlantSorry.planted\n' $PKG > $T/sax.lean
if [ $rc -eq 0 ] && lake env lean $T/sax.lean 2>&1 | grep -q sorryAx; then echo "PLANT_RED sorry (builds, sorryAx caught)"; else echo "PLANT_GREEN sorry rc=$rc"; fail=1; fi
rm -rf $PD .lake/build/lib/lean/$DIR/Bind/Plant .lake/build/ir/$DIR/Bind/Plant
if [ $fail -eq 0 ]; then echo "GATE PASS"; else echo "GATE FAIL"; fi
