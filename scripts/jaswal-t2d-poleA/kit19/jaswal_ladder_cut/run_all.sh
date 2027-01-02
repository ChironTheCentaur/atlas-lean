#!/bin/bash
# Restart-proof batch for ladder cut files: for each NAME and triple type, dump (24-cell chunks, skipped when present)
# then build every cell (skipped when its .done marker exists). Rerun the same command to resume after a restart.
# usage: run_all.sh BIG(skip|only|all) NAME... e.g. run_all.sh skip F22_4 F23_3      Env: ATLAS, LCUT_ROOT, LCUT_WORK.
BIG=$1; shift
KIT=$(cd $(dirname $0) && pwd)
for F in "$@"; do for T in 000 001 011 111; do
  bash $KIT/dump_driver.sh $F $T 24 || { echo "STOP dump $F $T"; exit 1; }
  if [ "$BIG" = all ]; then
    python3 -I $KIT/cell_driver.py $F $T --big skip; python3 -I $KIT/cell_driver.py $F $T --big only
  else
    python3 -I $KIT/cell_driver.py $F $T --big $BIG
  fi
done; done
echo ALLDONE $BIG "$@"
