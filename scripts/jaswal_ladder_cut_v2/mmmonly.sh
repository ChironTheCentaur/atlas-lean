#!/bin/bash
# Three-sweep (mmm) cells only: dump each mmm cell alone (DUMP_LO..HI = its index, ~1 min), then build it with
# cell_driver --only. Restart = rerun: cells with a .done are skipped, dumps already on disk are reused.
# usage: mmmonly.sh NAME:TYPE ...      e.g. mmmonly.sh F22_4:000 F23_3:000
# env: LCUT_ROOT (required, persistent), ATLAS (default: this checkout), LCUT_WEXTRA (default 12),
#      LCUT_PBUDGET (default 24000000), LCUT_CHUNK (default 60); LCUT_GITSAVE or LCUT_SAVE as for cell_driver.
#      MMM_ONLY=<regex>: only cells whose id matches (e.g. 'j012' for the 28,28,28-grid cells).
#      Big type-000 j012 cells in 15 GB: LCUT_EGROUP=1.2e8 LCUT_PBUDGET=12000000 LEAN_NUM_THREADS=1, alone.
# Prints "<cid> OK|FAIL ..." per cell (from cell_driver) and "CELLRC NAME TYPE cid rc=..", then MMMONLYDONE.
set -u
: "${LCUT_ROOT:?set LCUT_ROOT}"
export ATLAS=${ATLAS:-$(cd "$(dirname "$0")/../.." && pwd)} LCUT_WEXTRA=${LCUT_WEXTRA:-12} \
  LCUT_PBUDGET=${LCUT_PBUDGET:-24000000} LCUT_CHUNK=${LCUT_CHUNK:-60} LCUT_ROOT
KIT=$ATLAS/scripts/jaswal_ladder_cut; cd $ATLAS
for spec in "$@"; do
  F=${spec%%:*}; T=${spec#*:}; export LCUT_WORK=$LCUT_ROOT/work-mmm-${F}_$T; mkdir -p $LCUT_WORK
  CF=$ATLAS/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/Cut/$F/C$T.lean
  TIDX=$(python3 -c "print({'000':0,'001':1,'011':2,'111':3}['$T'])")
  CM=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Cut.$F.C$T; CN=D4Packing.CasePairs.Ladder.Cut.$F.C$T
  sed -e "s/DATAMOD/$F/g" -e "s/CELLIMPORT/$CM/g" -e "s/CELLNS/$CN/g" -e "s/TYPEIDX/$TIDX/g" $KIT/DumpCell.lean.in > scratch/LDump_${F}_$T.lean
  OUT=$LCUT_ROOT/dump-mmm/$F/$T; mkdir -p $OUT
  grep -oE '^/-- Cell [0-9]+ of the chart `c[0hm]{3}_j[n0-9]+`' $CF | awk '{print NR-1, $3, $7}' | tr -d '`' | grep ' cmmm_' | while read idx k ch; do
    J=${ch#cmmm_j}; cid=T${T}_mmm_j${J}_c$k; f=$OUT/c$(printf %03d $idx).tsv.gz
    [ -n "${MMM_ONLY:-}" ] && ! [[ $cid =~ $MMM_ONLY ]] && { echo "SKIPFILTER $cid"; continue; }
    [ -e $LCUT_ROOT/cells/$F/$T/$cid.done ] && { echo "SKIPDONE $cid"; continue; }
    if [ ! -s $f ]; then
      DUMP_LO=$idx DUMP_HI=$((idx+1)) DUMP_OUT=$LCUT_WORK/one_$idx.tsv lake env lean --run scratch/LDump_${F}_$T.lean > $LCUT_WORK/one_$idx.log 2>&1
      grep -q '^END' $LCUT_WORK/one_$idx.tsv && gzip -c $LCUT_WORK/one_$idx.tsv > $f.part && mv $f.part $f && rm $LCUT_WORK/one_$idx.tsv || { echo "DUMP FAIL $F $T $idx"; continue; }
    fi
    zcat $f | cut -f1,2 | grep -q "^$cid	OK" || { echo "MISMATCH $F $T $idx $cid"; continue; }
    python3 -I $KIT/cell_driver.py $F $T --dump $f --only $cid
    echo "CELLRC $F $T $cid rc=$?"
  done
done
echo MMMONLYDONE
