#!/bin/bash
# run_pB.sh : restart-proof driver for the remaining c2624 pA pole-slice runs on the spot VM (spec: BB7-T2f/pB/RUN_SPEC.md).
#   run_pB.sh init                 restore state from the bucket (run once after every VM start, before the workers)
#   run_pB.sh dumper D             dump stream D (0..ND-1): prep + dump of the slices D, D+ND, ... (in slices.txt order)
#   run_pB.sh worker K             build stream K (0..NW-1): PILOT, then slice by slice: BUILD tasks, then triple cells
#   run_pB.sh sync                 upload loop (every 60 s): dumps, cell records, cell replay files, module replay files
#   run_pB.sh status               what is done, per slice
# Stop: touch $W/STOP (every stream stops before its next task; nothing in flight is lost except the task itself), or
# pass the time of the budget cap as DEADLINE (epoch s): no task starts after DEADLINE - MARGIN.
# Every finished unit (dump chunk, cell, module) is in the bucket within ~60 s (sync) and restored by init; the kit's
# cell_driver.py skips a cell whose .done exists, lake replays a module whose outputs are restored.
# Env: W (job dir), ATLAS (checkout at the pinned commit), BUCKET (gs://.../pB), NW, ND, DEADLINE, MARGIN (s, default 5400).
set -u
: "${W:?}" "${ATLAS:?}" "${BUCKET:?}"
NW=${NW:-14}; ND=${ND:-3}; MARGIN=${MARGIN:-5400}; DEADLINE=${DEADLINE:-9999999999}
H=$(cd $(dirname $0) && pwd); KIT=${PB_KIT:-$H/../kit19}; CK=$KIT/jaswal_ladder_cut   # PB_KIT: only for the mock test
export LCUT_ROOT=$W/lcut LCUT_WORK=$W/work RUNS=$W/runs ATLAS PATH=$HOME/.elan/bin:$PATH
mkdir -p $LCUT_ROOT $LCUT_WORK $RUNS $W/locks $W/log $W/rep
P=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs
LIB=$ATLAS/.lake/build/lib/lean
slices() { grep -v "^#" ${PB_SLICES:-$H/slices.txt}; }
go() { [ ! -e $W/STOP ] && [ $(date +%s) -lt $((DEADLINE - MARGIN)) ]; }
log() { echo "$(date -u +%FT%TZ) $*" >> $W/log/events.log; }
# replay files of a module (olean, ilean, ir, trace, hash, ...): all build outputs whose stem is the module path
repl() { local f=$(echo $1 | tr . /); (cd $ATLAS && find .lake/build -path "*/$f.*" -type f 2>/dev/null); }
pack() {  # pack MOD... -> $W/rep/<MOD>.tgz (only if every module has an .olean)
  local m; for m in "$@"; do
    local L=$(repl $m); echo "$L" | grep -q '\.olean$' || { log "PACK-MISSING $m"; return 1; }
    (cd $ATLAS && tar czf $W/rep/$m.tgz.part $L) && mv $W/rep/$m.tgz.part $W/rep/$m.tgz
  done; }
dumped() { [ -e $W/locks/dump_A_$1_$2.done ]; }

case $1 in
init)
  for d in lcut/dump lcut/cells rep locks; do mkdir -p $W/$d; gsutil -m -q rsync -r $BUCKET/$d $W/$d 2>/dev/null; done
  rm -rf $W/locks/*.claim            # claims die with the VM
  if [ -n "${JOBA_TGZ:-}" ]; then     # job A's replay set (Data + Psd of all 15 slices, pairs 2-3): same sources, so lake replays them
    echo "218b065cd6f07e3738d2e8c27ee8c2e5fe370e2ea6bb86115ba2e3beea254055  $JOBA_TGZ" | sha256sum -c >/dev/null || { log "JOBA TGZ HASH MISMATCH"; exit 11; }
    tar xzf $JOBA_TGZ -C $ATLAS --exclude='*.lean' --exclude='*.json'; log "INIT job A replay set unpacked"
  fi
  # the engine every cell imports, built (or replayed) once before the streams start
  (cd $ATLAS && lake build $P.T2a.W19.FExPole $P.T2a.W19.FExUpSalted $P.T2a.W19.FExDecEq $P.T2a.FastCut $P.T2d.Layout \
     $P.T2d.PoleCut $P.Ladder.PoleCutAssembly $P.T2d.CountCut) > $W/log/init_engine.log 2>&1 || { log "ENGINE BUILD FAIL"; exit 12; }
  n=0; for t in $W/rep/*.tgz; do [ -e "$t" ] && tar xzf $t -C $ATLAS && n=$((n+1)); done
  log "INIT restored $n replay tarballs, $(ls $W/lcut/cells/*/*/*.done 2>/dev/null | wc -l) cell records"
  ;;
dumper)
  D=$2; i=0
  slices | while read N S; do
    [ $((i % ND)) -eq $D ] || { i=$((i+1)); continue; }; i=$((i+1))
    go || exit 0
    F=A_$S
    if [ ! -e $W/locks/prep_$F.done ]; then
      (cd $ATLAS && bash $KIT/jaswal_t2d_cut/prep_poleA.sh $S) > $W/log/prep_$F.log 2>&1 || { log "PREP FAIL $F"; exit 1; }
      grep PREPPOLE_OK $W/log/prep_$F.log > $W/locks/prep_$F.done
      pack $P.Ladder.Data.$F $P.Ladder.${F}Tab $P.Ladder.Cut.$F.CutTab $P.Ladder.Cut.$F.C000 $P.Ladder.Cut.$F.C001
      log "PREP $F $(cat $W/locks/prep_$F.done)"
    fi
    for T in 000 001; do
      dumped $S $T && continue
      go || exit 0
      bash $CK/dump_driver.sh $F $T 24 > $W/log/dump_${F}_$T.log 2>&1 || { log "DUMP FAIL $F $T"; exit 1; }
      touch $W/locks/dump_A_${S}_$T.done; log "DUMP $F $T $(tail -1 $W/log/dump_${F}_$T.log)"
    done
  done
  ;;
worker)
  K=$2
  cell() {  # cell F T CID : one cell through the kit, then its replay files
    local F=$1 T=$2 C=$3; local st=$LCUT_ROOT/cells/$F/$T
    [ -e $st/$C.done ] && return 0
    mkdir $W/locks/$F.$C.claim 2>/dev/null || return 0
    local t0=$(date +%s)
    python3 -I $CK/cell_driver.py $F $T --only $C > $W/log/cell_$C.$F.log 2>&1; local rc=$?
    # A normal search that ends with a few failing boxes (the kit puts the cell on its heavy list) is retried at once
    # with the heavy setting (LCUT_HEAVY=1: 12 extra bits for the M-leaf multipliers, depth 96, 600k boxes). Measured
    # 2027-01-01 on slice 1: 14 of 48 cells need it (every zero-sweep and every j3 cell) and all 14 close in 4-9 s.
    if [ ! -e $st/$C.done ] && [ -z "${LCUT_HEAVY:-}" ] && head -1 $st/$C.fail 2>/dev/null | grep -q '^GEN' \
       && grep -q "^$C " $st/heavy_${F}_$T.txt 2>/dev/null; then
      log "CELL $F $C normal search failed, heavy retry"; rm -f $st/$C.fail
      LCUT_HEAVY=1 python3 -I $CK/cell_driver.py $F $T --only $C > $W/log/cell_$C.$F.heavy.log 2>&1; rc=$?
    fi
    if [ -e $st/$C.done ]; then
      local mods=$(python3 -I -c "import json,sys; d=json.load(open('$st/$C.done')); print(' '.join('$P.Ladder.Cut.$F.'+k[:-5] for k in d['sha']))")
      pack $mods; log "CELL $F $C OK $(( $(date +%s)-t0 ))s"
    else log "CELL $F $C FAIL rc=$rc $(( $(date +%s)-t0 ))s"; fi
    rmdir $W/locks/$F.$C.claim; }
  build() {  # build MOD : one module (its deps are other tasks or already restored), then its replay files
    local M=$1; [ -e $W/locks/b.$M.done ] && return 0; mkdir $W/locks/b.$M.claim 2>/dev/null || return 0
    local t0=$(date +%s); bash $CK/build_seq.sh $M > $W/log/b.$M.log 2>&1; local rc=$?
    if [ $rc -eq 0 ] && pack $M; then touch $W/locks/b.$M.done; log "BUILD $M OK $(( $(date +%s)-t0 ))s $(tail -1 $W/log/b.$M.log)"
    else log "BUILD $M FAIL rc=$rc"; fi
    rmdir $W/locks/b.$M.claim; }
  # 1. the pilot (slice 1): 20 cells
  until dumped 2_385_2_398 000 && dumped 2_385_2_398 001; do go || exit 0; sleep 60; done
  grep -v '^#' $H/pilot.txt | awk '{print $1, $2}' | while read T C; do go || exit 0; cell A_2_385_2_398 $T $C; done
  [ -e $W/PILOT_ONLY ] && { log "worker $K: pilot done, PILOT_ONLY set"; exit 0; }
  # 2. slice by slice: count-row modules (slices 4-15), then the triple cells (3-sweep cells last, in step 3)
  slices | while read N S; do
    F=A_$S
    if [ $N -ge 4 ]; then
      D=$ATLAS/$(echo $P | tr . /)/T2d/CountA
      for M in $P.T2d.Pairs.PA$S $(ls $D/CA${S}_*.lean | sort -V | sed "s#.*/#$P.T2d.CountA.#; s#\.lean##") $P.T2d.CountA.KA$S $P.T2d.CountA.QA$S; do go || exit 0; build $M; done
    fi
    until dumped $S 000 && dumped $S 001; do go || exit 0; sleep 60; done
    for T in 000 001; do
      python3 -I - $LCUT_ROOT/dump/$F/$T <<'PY' | awk -v k=$K -v n=$NW 'NR % n == k' > $W/log/mine_${F}_${T}_$K.txt
import gzip, glob, sys
cs = sorted({l.split('\t', 2)[0] for c in glob.glob(sys.argv[1] + '/c*.tsv.gz') for l in gzip.open(c, 'rt') if l.split('\t')[1:2] == ['OK']},
            key=lambda c: (c.split('_')[1].count('m'), c))
print('\n'.join(c for c in cs if c.split('_')[1] != 'mmm'))
PY
      while read C; do go || exit 0; cell $F $T $C; done < $W/log/mine_${F}_${T}_$K.txt
    done
  done
  # 3. cells the box search did not close at normal depth (kit's heavy list): deeper search, streams 0..2 only
  [ $K -lt 3 ] || exit 0
  for hl in $LCUT_ROOT/cells/A_*/*/heavy_*.txt; do [ -e "$hl" ] || continue
    F=$(basename $(dirname $(dirname $hl))); T=$(basename $(dirname $hl))
    awk '{print $1}' $hl | sort -u | while read C; do go || exit 0; [ -e $LCUT_ROOT/cells/$F/$T/$C.done ] && continue
      rm -f $LCUT_ROOT/cells/$F/$T/$C.fail; LCUT_HEAVY=1 cell $F $T $C; done; done
  # 4. the 3-sweep cells (15, > 15 GB each): only streams 0..2, so at most three run at once
  [ $K -lt 3 ] || exit 0
  slices | while read N S; do F=A_$S; for T in 000 001; do
    python3 -I - $LCUT_ROOT/dump/$F/$T <<'PY' | while read C; do go || exit 0; cell $F $T $C; done
import gzip, glob, sys
print('\n'.join(sorted({l.split('\t', 2)[0] for c in glob.glob(sys.argv[1] + '/c*.tsv.gz') for l in gzip.open(c, 'rt')
      if l.split('\t')[1:2] == ['OK'] and l.split('_')[1] == 'mmm'})))
PY
  done; done
  ;;
sync)
  while true; do
    for d in lcut/dump lcut/cells rep locks; do gsutil -m -q rsync -r -x '.*\.part$|.*\.claim.*' $W/$d $BUCKET/$d; done
    gsutil -q cp $W/log/events.log $BUCKET/log/events.log
    [ -e $W/SYNC_STOP ] && break; sleep 60
  done
  ;;
pack)    # pack MOD... : replay files of the named modules into $W/rep (used by final_pB.sh)
  shift; pack "$@"
  ;;
status)
  slices | while read N S; do F=A_$S
    printf '%-3s %-18s prep:%s dump000:%s dump001:%s cells000:%4s cells001:%4s fails:%s\n' $N $F \
      $([ -e $W/locks/prep_$F.done ] && echo y || echo n) $(dumped $S 000 && echo y || echo n) $(dumped $S 001 && echo y || echo n) \
      $(ls $LCUT_ROOT/cells/$F/000/*.done 2>/dev/null | wc -l) $(ls $LCUT_ROOT/cells/$F/001/*.done 2>/dev/null | wc -l) \
      $(ls $LCUT_ROOT/cells/$F/*/*.fail 2>/dev/null | wc -l)
  done; grep -c BUILD.*OK $W/log/events.log 2>/dev/null | sed 's/^/modules built: /'
  ;;
esac
