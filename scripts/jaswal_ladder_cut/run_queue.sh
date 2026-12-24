#!/bin/bash
# One cloud stream over a shared queue of (NAME, TYPE) pairs; start several (2-3 fit a 16 GB container: Lean's RSS is
# mostly shared olean pages). A stream claims a pair by mkdir under LCUT_ROOT/claims/<boot id>/ (claims reset on a
# restart), dumps it and builds its cells (--big skip), then writes LCUT_SAVE/<NAME>_<TYPE>.complete.
# Restart: rerun the same streams. Finished cells restore from LCUT_SAVE/<NAME>_<TYPE>.tar; complete pairs are skipped.
# usage: run_queue.sh NAME...      Env: ATLAS LCUT_ROOT LCUT_SAVE (required), LCUT_QGROUP, LCUT_PBUDGET
set -u
KIT=$(cd $(dirname $0) && pwd)
: "${LCUT_SAVE:?set LCUT_SAVE to a durable directory}"
CL=$LCUT_ROOT/claims/$(cat /proc/sys/kernel/random/boot_id); mkdir -p $CL $LCUT_SAVE
for F in "$@"; do for T in 000 001 011 111; do
  [ -e $LCUT_SAVE/${F}_$T.complete ] && continue
  mkdir $CL/${F}_$T 2>/dev/null || continue
  echo "CLAIM $F $T $(date -u +%FT%TZ)"
  export LCUT_WORK=$LCUT_ROOT/work-${F}_$T
  bash $KIT/dump_driver.sh $F $T 24 || { echo "DUMP FAIL $F $T"; continue; }
  python3 -I $KIT/cell_driver.py $F $T --big skip && date -u +%FT%TZ > $LCUT_SAVE/${F}_$T.complete
  echo "PAIRDONE $F $T $(date -u +%FT%TZ)"
done; done
echo QUEUEDONE
