#!/bin/bash
# run_c241.sh : field c241 (Cert241F, 24 pole slices x triple types 000/001 = 48 rows, 2,654 cells), restart-proof.
#   ATL=<atlas-lean checkout at the pinned commit, `lake exe cache get` done>  W=<local work dir>  SAVE=<local ckpt dir>
#   BKT=gs://<bucket>/<prefix> (optional)  [P=16] [PB=6] [DEADLINE=2027-01-02T00:00Z]  bash run_c241.sh
# P, PB = worker counts (memory: phase 1 ~9 GB per worker, phase 2 15-30 GB). DEADLINE: no cell starts after it
# (cell_driver LCUT_DEADLINE, checked between cells), then the final save runs and the script exits 4 (rerun resumes).
# Phase 1: P (slice, type) pairs side by side, each = dump, normal pass, heavy pass (one Lean process each, <= ~9 GB).
# Phase 2: three-sweep cells, PB pairs side by side (LCUT_EGROUP/PBUDGET, one thread; expect 15-30 GB each), then a
# second heavy pass for the three-sweep cells whose search failed.
# Then every row (wire_cut must say " 0 open"), C241Final --rows (std-axiom #guard_msgs pin) and gate_c241.sh.
# Restart: rerun the same line. Finished cells are restored from SAVE (one tar per pair, bucket copy every 30 min via
# ckpt_c2302.sh, which is generic over SAVE/*.tar) and skipped; dump chunks and lake outputs that survived are reused.
# C241_FROM=rows skips phases 1-2. No bare `wait` anywhere: the checkpoint loop runs in the background until exit.
set -u
A=${ATL:?}; W=${W:?}; SAVE=${SAVE:?}; P=${P:-16}; PB=${PB:-6}; K=$A/scripts/jaswal_t2d_cut
export PATH=$HOME/.elan/bin:$PATH ATLAS=$A LCUT_ROOT=$W/lcut LCUT_WORK=$W/lcut-work LCUT_SAVE=$SAVE LCUT_KEEP=1 W
mkdir -p $W $SAVE; cd $A; LOG=$W/run_c241.log
say() { echo "$(date -u +%FT%TZ) $*" | tee -a $LOG; }
PIN=$(cat $K/PIN_C241)   # commit whose sources + kit this run uses; generated rows/cells/final may differ
git diff --quiet $PIN -- MathlibExt scripts ':!scripts/jaswal_t2d_cut/PIN_C241' ':!scripts/jaswal_t2d_cut/PIN_COMMIT' \
  ':!MathlibExt/**/Ladder/Cut/P2_*/Row*.lean' ':!MathlibExt/**/Ladder/Cut/P2_*/K*.lean' ':!MathlibExt/**/T2d/Triples/C241Final.lean' \
  || { say "TREE_DIFFERS_FROM_PIN $PIN (git diff $PIN)"; exit 2; }
say "TREE_OK pin=$PIN head=$(git rev-parse HEAD)"
M=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs
(cd $M/Ladder && sha256sum -c --quiet $K/c241/GENERATED_SHA256.txt) || { say "GENERATED_SOURCES_DIFFER"; exit 2; }
DL=0; [ -n "${DEADLINE:-}" ] && DL=$(date -u -d "$DEADLINE" +%s); export LCUT_DEADLINE=$DL
past() { [ $DL -gt 0 ] && [ $(date -u +%s) -ge $DL ]; }
# a tar cut short by a preemption mid-append would stop cell_driver's restore: set it aside, the bucket copy replaces it
for t in $SAVE/*.tar; do [ -f "$t" ] || continue; tar tf $t > /dev/null 2>&1 || { say "TORN_LOCAL $(basename $t) -> .torn"; mv $t $t.torn; }; done
if [ -n "${BKT:-}" ]; then
  SAVE=$SAVE BKT=$BKT bash $K/ckpt_c2302.sh restore | tee -a $LOG; [ ${PIPESTATUS[0]} = 0 ] || exit 2
  SAVE=$SAVE BKT=$BKT setsid nohup bash $K/ckpt_c2302.sh loop >> $W/ckpt.log 2>&1 &
  CKPID=$!; trap 'kill $CKPID 2>/dev/null; SAVE=$SAVE BKT=$BKT bash $K/ckpt_c2302.sh once >> $W/ckpt.log 2>&1' EXIT
fi
python3 -I $K/engine/check_engine.py . | tee -a $LOG | grep -q ENGINE_B_OK || exit 2
LP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs
SL=$(sed -n '/def Triples241 : Prop :=/,/^$/p' $M/T2d/Certs.lean | grep -o 'FP2_[0-9_]*\.TriplesOK' | sed 's/^FP2_//;s/\.TriplesOK$//')
[ $(echo $SL | wc -w) = 24 ] || { say "SLICES_NOT_24"; exit 2; }
sysctl -w vm.max_map_count=1048576 >/dev/null 2>&1 || true
T0=""; for s in $SL; do T0="$T0 $LP.Ladder.Cut.P2_$s.CutTab $LP.Ladder.Cut.P2_$s.C000 $LP.Ladder.Cut.P2_$s.C001 $LP.T2d.Triples.P2Cut_$s"; done
lake build $T0 $LP.Ladder.PoleCutAssembly $LP.T2a.FExUpSalted >> $LOG 2>&1 || { say "PREP_BUILD_FAIL"; exit 1; }
say PREP_OK
CK=$A/scripts/jaswal_ladder_cut_v2
pair1() {   # $1 = slice, $2 = type: dump, normal, heavy
  local F=P2_$1 T=$2
  [ $LCUT_DEADLINE -gt 0 ] && [ $(date -u +%s) -ge $LCUT_DEADLINE ] && return 0
  bash $CK/dump_driver.sh $F $T 24 >> $W/dump_${F}_$T.log 2>&1 || { echo "DUMP_FAIL $F $T"; return 1; }
  LCUT_X=0 python3 -I $CK/cell_driver.py $F $T >> $W/cells_${F}_${T}_normal.log 2>&1
  LCUT_HEAVY=1 LCUT_CHUNK=60 python3 -I $CK/cell_driver.py $F $T >> $W/cells_${F}_${T}_heavy.log 2>&1
  echo "PAIR1_END $F $T done=$(ls $W/lcut/cells/$F/$T/*.done 2>/dev/null | grep -vc '_\(leaf\|field\)\.done')"
}
pair2() {   # three-sweep cells of one pair
  local F=P2_$1 T=$2
  [ $LCUT_DEADLINE -gt 0 ] && [ $(date -u +%s) -ge $LCUT_DEADLINE ] && return 0
  LCUT_EGROUP=120000000 LCUT_PBUDGET=12000000 LEAN_NUM_THREADS=1 LCUT_CHUNK=60 \
    python3 -I $CK/cell_driver.py $F $T --big only >> $W/cells_${F}_${T}_big.log 2>&1
  LCUT_HEAVY=1 LCUT_CHUNK=60 python3 -I $CK/cell_driver.py $F $T >> $W/cells_${F}_${T}_heavy2.log 2>&1   # big cells whose search failed
  echo "PAIR2_END $F $T done=$(ls $W/lcut/cells/$F/$T/*.done 2>/dev/null | grep -vc '_\(leaf\|field\)\.done')"
}
export -f pair1 pair2; export CK
if [ "${C241_FROM:-}" != rows ]; then
  PAIRS=${PAIRS-$(for s in $SL; do echo "$s 000"; echo "$s 001"; done)}   # PAIRS="<slice> <type>" lines (default all 48; test knob)
  echo "$PAIRS" | grep . | xargs -r -P $P -L 1 bash -c 'pair1 $0 $1' | tee -a $LOG
  past || echo "$PAIRS" | grep . | xargs -r -P $PB -L 1 bash -c 'pair2 $0 $1' | tee -a $LOG
  past && { say "DEADLINE $DEADLINE reached: stopped between cells, saving; rerun the same line to resume"; exit 4; }
fi
OPEN=0
for s in $SL; do for T in 000 001; do
  F=P2_$s; D=$A/$M/Ladder/Cut/$F; S=$W/lcut/cells/$F/$T
  ls $S/*.done 2>/dev/null | xargs -r -n1 basename | sed 's/\.done$//' | grep -vE '_(leaf|field)$' | sort > $W/done_${F}_$T.txt
  MODS=""; for c in $(cat $W/done_${F}_$T.txt); do [ -f $D/K${c:1}.lean ] || tar xzf $S/mods/$c.tgz -C $D; MODS="$MODS $LP.Ladder.Cut.$F.K${c:1}"; done
  [ -z "$MODS" ] || lake build $MODS >> $W/kbuild.log 2>&1 || { say "KBUILD_FAIL $F $T"; exit 1; }
  python3 -I scripts/jaswal_ladder/wire/wire_cut.py row $F $T $W/done_${F}_$T.txt | tee -a $LOG
  grep -q " 0 open" <(tail -1 $LOG) || OPEN=1
done; done
[ $OPEN = 0 ] || { say "CELLS_OPEN: see wire_cut lines above and $W/lcut/cells/P2_*/*/*.fail; rerun after fixing"; exit 3; }
python3 -I $K/gen_final_241.py $M/T2d/Triples/C241Final.lean --rows
for s in $SL; do for T in 000 001; do lake build $LP.Ladder.Cut.P2_$s.Row$T >> $W/rows.log 2>&1 || { say "ROW_FAIL $s $T"; exit 1; }; done; done
lake build $LP.T2d.Triples.C241Final > $W/final.log 2>&1 && ! grep -q "^error" $W/final.log || { say "FINAL_FAIL (log $W/final.log)"; exit 1; }
say "FINAL_OK Cert241F std axioms (C241Final #guard_msgs pin)"
bash $K/gate_c241.sh $W | tee -a $LOG
