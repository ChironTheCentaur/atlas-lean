#!/bin/bash
# collect_pA.sh SHIP ATLAS : cloud collector checks of the pole-slice run (no Lean). SHIP = final_pB.sh's ship/ as pushed to
# jaswal-sp4-data; ATLAS = an atlas-lean checkout at the run's commit (clean; this script writes only under $TMPDIR).
#  a  the 58 shipped sources against shipped_sha256.txt
#  b  census by SET (census_pA.py): 30 tables, 1,575 cells, 0 open
#  c  regenerate the 30 rows from the shipped tables + done lists (wire_cut.py) and the 28 other files (gen_glue_counts,
#     gen_acut, gen_certAFinal --rows) from the commit: all 58 byte-identical to the shipped ones
#  d  PLANT: 3 cells dropped from one done list: census OPEN, and that row regenerates with 3 hypotheses and differs
# Prints COLLECT_PA PASS, exit 0, only if a-d all hold.
set -u
S=$(cd $1 && pwd); A=$(cd $2 && pwd); H=$(cd $(dirname $0) && pwd); KIT=$H/../kit19
PD=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs
X=$(mktemp -d); trap 'rm -rf $X' EXIT; ok=1
echo "== a"; (cd $S/src && sha256sum -c --quiet ../shipped_sha256.txt) && [ $(wc -l < $S/shipped_sha256.txt) -eq 58 ] || { echo "a FAIL"; ok=0; }
echo "== b"; python3 -I $H/census_pA.py $S/tables $S/done | tail -2; [ ${PIPESTATUS[0]} -eq 0 ] || { echo "b FAIL"; ok=0; }
echo "== c"
regen_rows() {  # regen_rows DONEDIR OUTDIR
  local R=$X/rows_$(basename $2) t s f T; mkdir -p $R/$PD/Ladder/Cut $2
  for t in $S/tables/A_*_C000.lean; do s=$(basename $t); s=${s#A_}; s=${s%_C000.lean}; mkdir -p $R/$PD/Ladder/Cut/A_$s
    for f in C000 C001 CutTab; do cp $S/tables/A_${s}_$f.lean $R/$PD/Ladder/Cut/A_$s/$f.lean; done; done
  (cd $R && for t in $S/tables/A_*_C000.lean; do s=$(basename $t); s=${s#A_}; s=${s%_C000.lean}
     for T in 000 001; do python3 -I $KIT/jaswal_ladder/wire/wire_cut.py row A_$s $T $1/done_A_${s}_$T.txt > /dev/null || exit 1
       cp $PD/Ladder/Cut/A_$s/Row$T.lean $2/A_${s}_Row$T.lean; done; done); }
regen_rows $S/done $X/rows
n=0; for f in $X/rows/*.lean; do b=$(basename $f .lean); s=${b%_Row*}; s=${s#A_}; T=${b##*_Row}
  cmp -s $f $S/src/$PD/Ladder/Cut/A_$s/Row$T.lean && n=$((n+1)) || echo "ROW DIFFERS A_$s $T"; done
echo "rows identical $n of 30"; [ $n -eq 30 ] || ok=0
G=$X/gen; git -C $A worktree add -q --detach $G HEAD && cd $G || exit 1
grep -v '^#' $H/../vm/slices.txt | while read k s; do [ $k -ge 4 ] && python3 -I $H/../gen_glue_counts.py $G $k $s > /dev/null; done
mkdir -p $PD/T2d/Triples
for s in $(grep -v '^#' $H/../vm/slices.txt | awk '{print $2}'); do mkdir -p $PD/Ladder/Cut/A_$s; cp $S/tables/A_${s}_C00?.lean $X/ 2>/dev/null
  cp $S/src/$PD/Ladder/Cut/A_$s/Row00?.lean $PD/Ladder/Cut/A_$s/ 2>/dev/null
  # gen_acut reads the FA file and the Data module only
  python3 -I $H/gen_acut.py $s $PD/T2d/Triples/ACut_$s.lean > /dev/null; done
python3 -I $H/gen_certAFinal.py $PD/T2d/CertAFinal.lean --rows > /dev/null
m=0; for f in $(awk '{print $2}' $S/shipped_sha256.txt | grep -v '/Row00'); do cmp -s $f $S/src/$f && m=$((m+1)) || echo "GEN DIFFERS $f"; done
echo "other generated identical $m of 28"; [ $m -eq 28 ] || ok=0
cd $X; git -C $A worktree remove --force $G
echo "== d (plant)"
mkdir -p $X/dp; cp $S/done/* $X/dp/; f=$(ls $X/dp/done_A_*_000.txt | head -1); sed -i '1,3d' $f
python3 -I $H/census_pA.py $S/tables $X/dp > $X/dp.out; c=$?; tail -1 $X/dp.out
regen_rows $X/dp $X/rowsP; b=$(basename $f .txt); s=${b#done_A_}; s=${s%_000}
h=$(grep "^    (h.* : Cell000 " $X/rowsP/A_${s}_Row000.lean | sort -u | wc -l); cmp -s $X/rowsP/A_${s}_Row000.lean $X/rows/A_${s}_Row000.lean; same=$?
echo "plant: census rc $c, row A_$s 000 hypotheses $h, differs $([ $same -ne 0 ] && echo yes || echo no)"
[ $c -eq 3 ] && [ $h -eq 3 ] && [ $same -ne 0 ] || { echo "d FAIL: the checks cannot see 3 missing cells"; ok=0; }
[ $ok -eq 1 ] && { echo "COLLECT_PA PASS"; exit 0; } || { echo "COLLECT_PA FAIL"; exit 1; }
