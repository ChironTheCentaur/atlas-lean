#!/bin/bash
# Rebuild cells that were handed to the PC (.big: one module out of memory in a 15 GB container) in the cloud, one
# cell at a time. What makes them fit (2026-12-25, m8 T000_mm0_j01_c0: 41 min, 64 modules, peak 12.8 GB):
#   * one module per kernel check and 8e6 piece groups (R2820_HEAVYSPLIT=1), and
#   * fewer elevation groups (--egroup 1.2e8: 6 groups, not 15). The top check helev sums one term per group and grew
#     ~0.5 GB a term (15 groups: 13.2 GB, killed; 6: 9.95 GB; 3: 7.0 GB), while a group check grows with its pieces
#     (6e7: <= 7.9 GB; 1.2e8: <= 11.4 GB; 3e8: killed at 13.2 GB).
# Per cell: dump only that cell (DumpCell.lean, DUMP_ONLY, ~5-9 min, local disk), build it with cell_driver.py --only
# (ledger record + batch tar in ROOT), then move the batch tar to the results branch (move_batches.sh). A cell whose
# ledger record exists is skipped, so a rerun after a restart resumes; a restart loses at most the cell in flight
# (< 1 h). The .big marker stays: the PC list is left as it is until the whole set is rebuilt.
# big_rerun_pk.sh: big_rerun.sh (837y4h b8650dfd2) with the second-sweep box cap from R2820_MAXBOXES and the generator
# kit from R2820_GEN (default $ATLAS/scripts/jaswal_rootb_cut), for the 37 PC_KEEP cells.
# R2820_PHASE (pckeep, 2026-12-28): all (default: as before) | gen: dump + box search only (cell_driver_pk.py
# --gen-only), so several lists can search side by side in one tree | build: split + build + ledger + move, reusing
# a finished search (--reuse-gen; no marker: it searches first). R2820_NOPURGE=1 skips purge.py (keep the outputs
# for the pack step / a local assembly). Per-cell dump scratch files, so parallel gen lanes never share one.
# usage: big_rerun_pk.sh LIST RESULTS_CHECKOUT    LIST lines: "FILE TYPE CID [EGROUP]" (e.g. "F28_20_m8 000 T000_mm0_j01_c0")
set -u
GEN=${R2820_GEN:-${ATLAS:-/home/user/atlas-lean}/scripts/jaswal_rootb_cut}; LIST=$1; RES=$2
MB=${R2820_MAXBOXES:-60000}   # second-sweep box cap: the PC_KEEP full-box and near-tight cells need 3000000
export R2820_ROOT=${R2820_ROOT:-/mnt/project-files/board-1215-sidework/BB7-rootb/c2820}
export R2820_WORK=${R2820_WORK:-/home/user/wb}; mkdir -p $R2820_WORK/dump
EG=${R2820_EGROUP:-1.2e8}
export R2820_HEAVYSPLIT=1
export PATH=$HOME/.elan/bin:$PATH
B=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cells
cd ${ATLAS:-/home/user/atlas-lean}; mkdir -p scratch
while read -r F T C E; do
  [ -z "${C:-}" ] && continue
  e=${E:-$EG}   # optional 4th field: this cell's --egroup (three-free cells need a bigger one)
  export R2820_GENARGS="--Bp 64 --Br 48 --egroup $e;--Bp 96 --Br 64 --depth 96 --maxboxes $MB --egroup $e"
  echo "CELL $F $T $C egroup=$e maxboxes=$MB $(date -u +%FT%TZ)"
  if python3 -I -c "import sys; sys.path.insert(0, '$GEN'); import ledger; sys.exit(0 if ledger.is_done('$F', '$T', '$C') else 1)"; then
    echo "SKIP $F $T $C (in the ledger)"; continue; fi
  d=$R2820_WORK/dump/$C.tsv
  if [ ! -s $d.gz ]; then
    TI=$(python3 -c "print({'000':0,'001':1,'011':2,'111':3}['$T'])")
    sed -e "s/CELLIMPORT/$B.$F.Cut.L$T/" -e "s/CELLNS/D4Packing.CasePairs.RootB.Cells.$F.L$T/" \
        -e "s/TYPEIDX/$TI/" -e "s/DATAMOD/$F/g" $GEN/DumpCell.lean > scratch/Dump_${F}_${T}_$C.lean
    DUMP_ONLY=$C DUMP_OUT=$d lake env lean --run scratch/Dump_${F}_${T}_$C.lean > $d.log 2>&1
    grep -q '^END' $d && grep -q "^$C	OK" $d || { echo "DUMPFAIL $F $T $C"; rm -f $d; continue; }
    gzip -1 -c $d > $d.gz.part && mv $d.gz.part $d.gz && rm -f $d
  fi
  PH=${R2820_PHASE:-all}; CD=$(dirname "$(readlink -f "$0")")/cell_driver_pk.py
  if [ $PH = gen ]; then R2820_GEN=$GEN python3 -I $CD $F $T --only $C --dump $d.gz --gen-only; continue; fi
  R2820_GEN=$GEN python3 -I $CD $F $T --only $C --dump $d.gz $([ $PH = build ] && echo --reuse-gen)
  if python3 -I -c "import sys; sys.path.insert(0, '$GEN'); import ledger; sys.exit(0 if ledger.is_done('$F', '$T', '$C') else 1)"; then
    rm -f $d.gz
    bash $GEN/move_batches.sh "$RES" || { echo "MOVE FAILED: stopping (the batch tar stays in ROOT/batches)"; exit 4; }
    [ "${R2820_NOPURGE:-0}" = 1 ] || python3 -I $GEN/purge.py | tail -1   # free the disk: finished cells' build outputs (a 14 GB swapfile filled it, 12-26)
  fi
done < "$LIST"
echo ALLDONE
