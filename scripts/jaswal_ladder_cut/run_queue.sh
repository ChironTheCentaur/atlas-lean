#!/bin/bash
# One cloud stream over a shared queue of (NAME, TYPE) pairs; start several (2-3 fit a 16 GB container: Lean's RSS is
# mostly shared olean pages). A stream claims a pair by mkdir LCUT_SAVE/claims/<NAME>_<TYPE> (shared by every
# container), keeps the claim alive by touching it every 5 min, and a claim untouched for 30 min is stale (its
# container restarted) and may be taken over. It dumps the pair, builds its cells (--big skip), then writes
# LCUT_SAVE/<NAME>_<TYPE>.complete.
# Restart: rerun the same streams. Finished cells restore from LCUT_SAVE/<NAME>_<TYPE>.tar; complete pairs are skipped.
# usage: run_queue.sh NAME...      Env: ATLAS LCUT_ROOT LCUT_SAVE (required), LCUT_QGROUP, LCUT_PBUDGET
set -u
KIT=$(cd $(dirname $0) && pwd)
: "${LCUT_SAVE:?set LCUT_SAVE to a durable directory}"
CL=$LCUT_SAVE/claims; mkdir -p $CL
for F in "$@"; do for T in 000 001 011 111; do
  [ -e $LCUT_SAVE/${F}_$T.complete ] && continue
  if ! mkdir $CL/${F}_$T 2>/dev/null; then
    [ -n "$(find $CL/${F}_$T -maxdepth 0 -mmin +30 2>/dev/null)" ] || continue
    rmdir $CL/${F}_$T 2>/dev/null; mkdir $CL/${F}_$T 2>/dev/null || continue; echo "STALE CLAIM TAKEN $F $T"
  fi
  echo "CLAIM $F $T $(date -u +%FT%TZ)"
  ( while sleep 300; do touch $CL/${F}_$T; done ) & HB=$!
  export LCUT_WORK=$LCUT_ROOT/work-${F}_$T
  bash $KIT/dump_driver.sh $F $T 24 || { echo "DUMP FAIL $F $T"; continue; }
  python3 -I $KIT/cell_driver.py $F $T --big skip && date -u +%FT%TZ > $LCUT_SAVE/${F}_$T.complete
  kill $HB
  echo "PAIRDONE $F $T $(date -u +%FT%TZ)"
done; done
echo QUEUEDONE
