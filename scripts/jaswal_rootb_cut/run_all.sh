#!/bin/bash
# Restart-proof batch (port of scripts/jaswal_t2a_cut/run_all.sh): per triple type, dump (24-cell chunks,
# skipped when present) then build (cells skipped when their .done marker exists). Rerun to resume.
# usage: run_all.sh FILE(F28_20_m6|m7|m8) BIG(skip|only|all) TYPE...   Env: ATLAS, R2820_ROOT, R2820_WORK.
F=$1; BIG=$2; shift 2
GEN=$(cd $(dirname $0) && pwd)
for T in "$@"; do
  bash $GEN/dump_driver.sh $F $T 96 24
  python3 -I $GEN/cell_driver.py $F $T --big $BIG
done
echo ALLDONE $F $BIG "$@"
