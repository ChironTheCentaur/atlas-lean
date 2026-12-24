#!/bin/bash
# One cloud stream over a shared queue of (NAME, TYPE) pairs; start several (2-3 fit a 16 GB container: Lean's RSS is
# mostly shared olean pages).
# Claims (shared by every container): a stream claims a pair by mkdir LCUT_SAVE/claims/<NAME>_<TYPE> and writes the
# file hb in it ("<owner> <epoch seconds>"), rewriting it every 2 min. Directory mtimes do not propagate between
# containers on the project mount, file contents do, so liveness is read from hb only. A claim whose hb is older than
# 30 min (or that has no hb and is older than 30 min, from the pre-hb kit) is stale and may be taken over: the taker
# writes its own hb, waits 20 s and keeps the pair only if hb still names it. cell_driver.py re-reads hb before every
# cell and before every tar append and stops (exit 3) if another owner holds the pair, so two streams never append to
# one tar. It dumps the pair, builds its cells (--big skip), then writes LCUT_SAVE/<NAME>_<TYPE>.complete.
# Restart: rerun the same streams. Finished cells restore from LCUT_SAVE/<NAME>_<TYPE>.tar; complete pairs are skipped.
# usage: run_queue.sh NAME...      Env: ATLAS LCUT_ROOT LCUT_SAVE (required), LCUT_QGROUP, LCUT_PBUDGET
set -u
KIT=$(cd $(dirname $0) && pwd)
: "${LCUT_SAVE:?set LCUT_SAVE to a durable directory}"
CL=$LCUT_SAVE/claims; mkdir -p $CL
export LCUT_OWNER="$(hostname)-$(cut -c1-8 /proc/sys/kernel/random/boot_id)-$$"
hbw() { echo "$LCUT_OWNER $(date +%s)" > $1/hb.$$ && mv -f $1/hb.$$ $1/hb; }
owner() { cut -d' ' -f1 $1/hb 2>/dev/null; }
stale() {   # 0 if the claim at $1 may be taken over
  local t; t=$(cut -d' ' -f2 $1/hb 2>/dev/null)
  if [ -n "$t" ]; then [ $(( $(date +%s) - t )) -gt 1800 ]; return; fi
  [ -n "$(find $1 -maxdepth 0 -mmin +30 2>/dev/null)" ]
}
CUR=''
# Stopping a stream with SIGTERM/SIGINT (pkill -f run_queue.sh) releases the pair it holds at once.
trap '[ -n "$CUR" ] && [ "$(owner $CUR)" = "$LCUT_OWNER" ] && { echo "released 0" > $CUR/hb.$$ && mv -f $CUR/hb.$$ $CUR/hb; echo "RELEASED $CUR"; }; kill $HB 2>/dev/null; exit 143' TERM INT
HB=''
for F in "$@"; do for T in 000 001 011 111; do
  P=$CL/${F}_$T
  [ -e $LCUT_SAVE/${F}_$T.complete ] && continue
  if mkdir $P 2>/dev/null; then hbw $P
  else
    stale $P || continue
    hbw $P; sleep 20; [ "$(owner $P)" = "$LCUT_OWNER" ] || continue
    echo "STALE CLAIM TAKEN $F $T"
  fi
  echo "CLAIM $F $T $LCUT_OWNER $(date -u +%FT%TZ)"
  CUR=$P
  ( while sleep 120; do [ "$(owner $P)" = "$LCUT_OWNER" ] || exit; hbw $P; done ) & HB=$!
  export LCUT_WORK=$LCUT_ROOT/work-${F}_$T LCUT_CLAIM=$P
  if bash $KIT/dump_driver.sh $F $T 24; then
    python3 -I $KIT/cell_driver.py $F $T --big skip && date -u +%FT%TZ > $LCUT_SAVE/${F}_$T.complete
    echo "PAIRDONE $F $T rc=$? $(date -u +%FT%TZ)"
  else
    echo "DUMP FAIL $F $T"
  fi
  kill $HB 2>/dev/null; CUR=''
done; done
echo QUEUEDONE
