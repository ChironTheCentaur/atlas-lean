#!/bin/bash
# Restart-proof batch: for each triple type, dump (24-cell chunks, skipped when present) then build
# (cells skipped when their .done marker exists). Rerun the same command to resume after a restart.
# usage: run_all.sh FILE(le|ge) BIG(skip|only) TYPE...      e.g. run_all.sh le only 000 001 011 111
# Env: ATLAS, C2720_ROOT, C2720_WORK (see cell_driver.py).
F=$1; BIG=$2; shift 2
GEN=$(cd $(dirname $0) && pwd)
for T in "$@"; do
  bash $GEN/dump_driver.sh $F $T 96 24
  python3 -I $GEN/cell_driver.py $F $T --big $BIG
done
echo ALLDONE $F $BIG "$@"
