#!/bin/bash
# run_c2302.sh : field c2302 (Cert2302F, ladders/N23/m2.json) end to end on one machine, restart-proof.
#   ATL=<atlas-lean checkout at the pinned commit, `lake exe cache get` done>  W=<work dir on local disk>
#   SAVE=<checkpoint dir on local disk>  BKT=gs://<bucket>/<prefix> (optional)  [STREAMS=3] [SHARDS=1]  bash run_c2302.sh
# With BKT: SAVE is restored from the bucket at start, saved to it every 30 min (ckpt_c2302.sh loop) and at the end.
# Rerun the same line after any restart: finished cells are restored from SAVE and skipped, dumps and lake outputs that
# survived are reused. Every unit of work (one dump chunk, one cell, one lake module) is far under an hour.
set -u
A=${ATL:?}; W=${W:?}; SAVE=${SAVE:?}; ST=${STREAMS:-3}; K=$A/scripts/jaswal_t2d_cut
export PATH=$HOME/.elan/bin:$PATH ATLAS=$A LCUT_ROOT=$W/lcut LCUT_WORK=$W/lcut-work LCUT_SAVE=$SAVE LCUT_KEEP=1
mkdir -p $W $SAVE; cd $A; LOG=$W/run_c2302.log
say() { echo "$(date -u +%FT%TZ) $*" | tee -a $LOG; }
PIN=$(cat $K/PIN_COMMIT)   # the commit whose Lean sources and kit this run uses (only PIN_COMMIT itself may differ)
git diff --quiet $PIN -- MathlibExt scripts ':!scripts/jaswal_t2d_cut/PIN_COMMIT' ':!scripts/jaswal_t2d_cut/PIN_C241' \
  ':!MathlibExt/**/Ladder/Cut/F23_2/Row*.lean' ':!MathlibExt/**/Ladder/Cut/F23_2/K*.lean' ':!MathlibExt/**/T2d/Triples/M2Final.lean' \
  || { say "TREE_DIFFERS_FROM_PIN $PIN (git diff $PIN)"; exit 2; }
say "TREE_OK pin=$PIN head=$(git rev-parse HEAD)"
if [ -n "${BKT:-}" ]; then
  SAVE=$SAVE BKT=$BKT bash $K/ckpt_c2302.sh restore | tee -a $LOG; [ ${PIPESTATUS[0]} = 0 ] || exit 2
  SAVE=$SAVE BKT=$BKT setsid nohup bash $K/ckpt_c2302.sh loop >> $W/ckpt.log 2>&1 &
  CKPID=$!; trap 'kill $CKPID 2>/dev/null; SAVE=$SAVE BKT=$BKT bash $K/ckpt_c2302.sh once >> $W/ckpt.log 2>&1' EXIT
fi
python3 -I $K/engine/check_engine.py . | tee -a $LOG | grep -q ENGINE_B_OK || exit 2
LP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs
sysctl -w vm.max_map_count=1048576 >/dev/null 2>&1 || true
lake build $LP.Ladder.Cut.F23_2.CutTab $LP.Ladder.Cut.F23_2.C000 $LP.Ladder.Cut.F23_2.C001 $LP.Ladder.Cut.F23_2.C011 \
  $LP.T2d.Triples.M2Cut $LP.T2a.FExUpSalted >> $LOG 2>&1 || { say "PREP_BUILD_FAIL"; exit 1; }
say PREP_OK
CK=$A/scripts/jaswal_ladder_cut_v2
SH=${SHARDS:-1}   # drivers per triple type (cell_driver --shard K/N: disjoint cells, same mix of sizes)
pass_type() {   # one pass of one type over SH shards side by side; $2... = env assignments
  local T=$1; shift; local tag=$1; shift
  local pids=""
  for ((k=0; k<SH; k++)); do
    env "$@" python3 -I $CK/cell_driver.py F23_2 $T $( [ $SH -gt 1 ] && echo --shard $k/$SH ) $( [ $tag = big ] && echo --big only ) \
      >> $W/cells_${T}_${tag}_s$k.log 2>&1 &
    pids="$pids $!"
  done; wait $pids   # only these drivers: a bare wait would also wait for the never-ending checkpoint loop
}
type_stream() {   # one triple type: dump, normal cells, three-sweep cells, heavy pass
  local T=$1
  bash $CK/dump_driver.sh F23_2 $T 24 >> $W/dump_$T.log 2>&1 || { say "DUMP_FAIL $T"; return 1; }
  pass_type $T normal LCUT_X=0
  pass_type $T big LCUT_EGROUP=120000000 LCUT_PBUDGET=12000000 LEAN_NUM_THREADS=1 LCUT_CHUNK=60
  pass_type $T heavy LCUT_HEAVY=1 LCUT_CHUNK=60
  say "STREAM_END $T done=$(ls $W/lcut/cells/F23_2/$T/*.done 2>/dev/null | grep -vc '_\(leaf\|field\)\.done') fail=$(ls $W/lcut/cells/F23_2/$T/*.fail 2>/dev/null | wc -l)"
}
# STREAMS=3: the three types side by side, each with SHARDS drivers: 3 x SHARDS Lean processes, each <= ~14 GB
# (give each 16 GB: SHARDS=4 wants a 192 GB box). STREAMS=1: one type after another.
# C2302_FROM=rows skips the cell passes (to rerun only the assembly, or to test it on a partial state)
if [ "${C2302_FROM:-}" != rows ]; then
  if [ "$ST" -ge 3 ]; then SP=""; for T in 000 001 011; do type_stream $T & SP="$SP $!"; done; wait $SP
  else for T in 000 001 011; do type_stream $T; done; fi
fi
# Rows: every cell module present and built (one lake call per cell, so a lost disk never rebuilds two at once)
D=$A/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/Cut/F23_2
OPEN=0
for T in 000 001 011; do
  S=$W/lcut/cells/F23_2/$T; ls $S/*.done 2>/dev/null | xargs -r -n1 basename | sed 's/\.done$//' | grep -vE '_(leaf|field)$' | sort > $W/done_$T.txt
  for c in $(cat $W/done_$T.txt); do
    [ -f $D/K${c:1}.lean ] || tar xzf $S/mods/$c.tgz -C $D
    lake build $LP.Ladder.Cut.F23_2.K${c:1} >> $W/kbuild_$T.log 2>&1 || { say "KBUILD_FAIL $c"; exit 1; }
  done
  python3 -I scripts/jaswal_ladder/wire/wire_cut.py row F23_2 $T $W/done_$T.txt | tee -a $LOG
  grep -q " 0 open" <(tail -1 $LOG) || OPEN=1
done
[ $OPEN = 0 ] || { say "CELLS_OPEN: see wire_cut lines above and $W/lcut/cells/F23_2/*/*.fail; rerun after fixing"; exit 3; }
python3 -I $K/gen_final_m2.py MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Triples/M2Final.lean
for T in 000 001 011; do lake build $LP.Ladder.Cut.F23_2.Row$T >> $W/rows.log 2>&1 || { say "ROW_FAIL $T"; exit 1; }; done
lake build $LP.T2d.Triples.M2Final > $W/final.log 2>&1 && ! grep -q "^error" $W/final.log || { say "FINAL_FAIL (log $W/final.log)"; exit 1; }
say "FINAL_OK Cert2302F std axioms (M2Final #guard_msgs pin)"
bash $K/gate_c2302.sh $W | tee -a $LOG
