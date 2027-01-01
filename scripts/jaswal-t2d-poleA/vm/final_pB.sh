#!/bin/bash
# final_pB.sh : after the pole-slice cells (run_pB.sh), on the VM: field pA (CertAF) of c2624 from its cells.
#   1 done lists + census by SET (every cell of the 30 tables C000/C001 has a .done)      exit 3 if cells are open
#   2 generate: 30 rows (wire_cut.py), FA4-15 (gen_glue_counts.py), 15 ACut (gen_acut.py), CertAFinal (--rows)
#   3 build them one module at a time (build_seq.sh), pack each module's replay files into $W/rep (run_pB.sh pack)
#   4 axioms: CertAFinal's own #guard_msgs pin, plus a planted sorry that must make the same pin fail
#   5 text for the collector: $W/ship/ (done lists, tables, generated sources, .done records, sums, logs)
# Env as run_pB.sh (W ATLAS BUCKET; DEADLINE honoured between modules). Rerun after any exit: finished steps are skipped
# (modules with a packed replay file and unchanged source are not rebuilt; lake replays them).
set -u
: "${W:?}" "${ATLAS:?}"
H=$(cd $(dirname $0) && pwd); KIT=${PB_KIT:-$H/../kit19}; CK=$KIT/jaswal_ladder_cut; C=$H/../collect
export PATH=$HOME/.elan/bin:$PATH ATLAS
P=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs; PD=$(echo $P | tr . /)
S=$W/ship; mkdir -p $S/done $S/tables $S/src $S/records $W/log
log() { echo "$(date -u +%FT%TZ) FINAL $*" | tee -a $W/log/final.log; }
go() { [ ! -e $W/STOP ] && [ $(date +%s) -lt $(( ${DEADLINE:-9999999999} - 600 )) ]; }
SL=$(grep -v '^#' $H/slices.txt | awk '{print $2}')
cd $ATLAS
# 1. done lists and the census, by set
for s in $SL; do for T in 000 001; do
  d=$W/lcut/cells/A_$s/$T
  ls $d/*.done 2>/dev/null | xargs -rn1 basename | sed 's/\.done$//' | grep -v '_plant\|_leaf\|_field' | sort > $S/done/done_A_${s}_$T.txt
  cp $PD/Ladder/Cut/A_$s/C$T.lean $S/tables/A_${s}_C$T.lean
done; cp $PD/Ladder/Cut/A_$s/CutTab.lean $S/tables/A_${s}_CutTab.lean; done
python3 -I $C/census_pA.py $S/tables $S/done > $S/census.txt; rc=$?
tail -3 $S/census.txt | tee -a $W/log/final.log
[ $rc -eq 0 ] || { log "cells open (census rc=$rc): rerun run_pB.sh workers (heavy pass), then this script"; exit 3; }
# 2. generate (outputs go into the checkout; their sha256 are recorded)
mkdir -p $PD/T2d/Triples
for s in $SL; do for T in 000 001; do python3 -I $KIT/jaswal_ladder/wire/wire_cut.py row A_$s $T $S/done/done_A_${s}_$T.txt > /dev/null || exit 1; done; done
grep -v '^#' $H/slices.txt | while read k s; do [ $k -ge 4 ] && { python3 -I $H/../gen_glue_counts.py $ATLAS $k $s > /dev/null || exit 1; }; done || exit 1
for s in $SL; do python3 -I $C/gen_acut.py $s $PD/T2d/Triples/ACut_$s.lean > /dev/null || exit 1; done
python3 -I $C/gen_certAFinal.py $PD/T2d/CertAFinal.lean --rows > /dev/null || exit 1
GEN=$( { for s in $SL; do echo $PD/Ladder/Cut/A_$s/Row000.lean $PD/Ladder/Cut/A_$s/Row001.lean $PD/T2d/Triples/ACut_$s.lean; done
        grep -v '^#' $H/slices.txt | awk '$1>=4{print "'$PD'/T2d/Files/FA"$2".lean"}'; echo $PD/T2d/CertAFinal.lean; } | tr ' ' '\n' | sort)
sha256sum $GEN > $S/shipped_sha256.txt; [ $(wc -l < $S/shipped_sha256.txt) -eq 58 ] || { log "expected 58 generated files"; exit 1; }
for f in $GEN; do mkdir -p $S/src/$(dirname $f); cp $f $S/src/$f; done
log "generated 58 files"
# 3. build, in dependency order, one module at a time
MODS=$( grep -v '^#' $H/slices.txt | awk '$1>=4{print "'$P'.T2d.Files.FA"$2}'
        for s in $SL; do echo $P.Ladder.Cut.A_$s.Row000 $P.Ladder.Cut.A_$s.Row001 $P.T2d.Triples.ACut_$s; done; echo $P.T2d.CertAFinal )
for m in $MODS; do
  go || { log "stopped before $m"; exit 4; }
  f=$(echo $m | tr . /).lean
  [ -e $W/locks/b.$m.done ] && [ "$(cat $W/locks/b.$m.done)" = "$(sha256sum < $f)" ] && continue
  bash $CK/build_seq.sh $m >> $W/log/final_build.log 2>&1 || { log "BUILD FAIL $m (see final_build.log)"; exit 1; }
  W=$W ATLAS=$ATLAS BUCKET=${BUCKET:-none} bash $H/run_pB.sh pack $m || exit 1
  sha256sum < $f > $W/locks/b.$m.done; log "built $m $(tail -1 $W/log/final_build.log)"
done
# 4. axioms: the pin is inside CertAFinal (#guard_msgs: std axioms only, else the build above fails). Show it can fail:
mkdir -p $ATLAS/scratch
cat > $ATLAS/scratch/PlantCertAF.lean <<'LEAN'
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.CertAFinal
theorem plantCertAF : D4Packing.CasePairsData.CertAF := by
  have _ := D4Packing.CasePairs.T2d.CertAFinal.certAF
  exact sorry
/-- info: 'plantCertAF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms plantCertAF
LEAN
lake env lean $ATLAS/scratch/PlantCertAF.lean > $S/plant.out 2>&1
grep -q 'sorryAx' $S/plant.out && grep -q 'error' $S/plant.out || { log "PLANT NOT RED: the axiom pin cannot fail"; exit 1; }
printf 'import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.CertAFinal\n#print axioms D4Packing.CasePairs.T2d.CertAFinal.certAF\n' > $ATLAS/scratch/AxCertAF.lean
lake env lean $ATLAS/scratch/AxCertAF.lean > $S/axioms.out 2>&1
grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" $S/axioms.out && ! grep -q sorryAx $S/axioms.out || { log "AXIOMS NOT STANDARD"; exit 1; }
# 5. text for the collector
for s in $SL; do for T in 000 001; do mkdir -p $S/records/A_$s/$T; cp $W/lcut/cells/A_$s/$T/*.done $S/records/A_$s/$T/; done; done
# the W19 engine (new in #1738, built by run_pB.sh init, not packed there): own list, the PC adds it only where its tree lacks it
ENG="FastFEx FastFExPieces FExBridge FExCut FExPole FExDecEq FExUpSalted"
for e in $ENG; do [ -e $W/rep/$P.T2a.W19.$e.tgz ] || W=$W ATLAS=$ATLAS BUCKET=${BUCKET:-none} bash $H/run_pB.sh pack $P.T2a.W19.$e || exit 1; done
(cd $W/rep && sha256sum *.tgz) > $S/REPLAY_SHA256SUMS
# PC image lists for collect/merge_tgz.py (one tar stream per squash image; object paths are bucket-relative)
(cd $ATLAS && tar czf $W/rep/_src_prep.tgz $(for s in $SL; do echo $PD/Ladder/Data/A_$s.lean $PD/Ladder/A_${s}Tab.lean \
   $PD/Ladder/Cut/A_$s/CutTab.lean $PD/Ladder/Cut/A_$s/C000.lean $PD/Ladder/Cut/A_$s/C001.lean; done) $GEN)
(cd $W/rep && sha256sum _src_prep.tgz | awk '{print $1, "rep/"$2}') > $S/pc_src.list
for s in $SL; do for T in 000 001; do (cd $W/lcut/cells && sha256sum A_$s/$T/mods/*.tgz) | awk -v p=$PD/Ladder/Cut/A_$s '{print $1, "lcut/cells/"$2, p}'; done; done >> $S/pc_src.list
grep -v ' _src_prep.tgz$' $S/REPLAY_SHA256SUMS | grep -v '\.T2a\.W19\.' | awk '{print $1, "rep/"$2}' > $S/pc_rep.list
grep '\.T2a\.W19\.' $S/REPLAY_SHA256SUMS | awk '{print $1, "rep/"$2}' > $S/pc_engine.list; [ $(wc -l < $S/pc_engine.list) -eq 7 ] || { log "engine list"; exit 1; }
miss=$(for s in $SL; do for T in 000 001; do sed "s#^#A_$s/$T/mods/#; s#\$#.tgz#" $S/done/done_A_${s}_$T.txt; done; done | (cd $W/lcut/cells && while read f; do [ -e "$f" ] || echo $f; done) | wc -l)
[ $miss -eq 0 ] || { log "pc_src.list: $miss cells without a source tgz"; exit 1; }
cp $W/log/events.log $W/log/final.log $S/ 2>/dev/null
echo "GATE_PA PASS $(date -u +%FT%TZ) commit $(git -C $ATLAS rev-parse HEAD)" | tee $S/GATE.txt | tee -a $W/log/final.log
# 6. upload: the packs (rep/, incl. _src_prep.tgz and the engine) and ship/, read back by sums before the gate line counts
if [ -n "${BUCKET:-}" ] && [ "$BUCKET" != none ]; then
  for d in rep lcut/cells ship; do gsutil -m -q rsync -r -x '.*\.part$' $W/$d $BUCKET/$d || { log "UPLOAD FAIL $d"; exit 5; }; done
  gsutil cat $BUCKET/ship/GATE.txt | cmp -s - $S/GATE.txt || { log "UPLOAD READBACK FAIL"; exit 5; }
  diff <(gsutil ls "$BUCKET/rep/*.tgz" | sed 's#.*/##' | sort) <(ls $W/rep | grep '\.tgz$' | sort) > /dev/null || { log "UPLOAD SET rep differs"; exit 5; }
  log "UPLOADED rep lcut/cells ship to $BUCKET"
fi
