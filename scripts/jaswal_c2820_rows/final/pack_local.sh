#!/bin/bash
# Pack cells that were built in THIS tree (the PC's PC_KEEP lanes) into LOCAL/<file>/<type>/<cid>.tgz without pushing,
# for final_2820.sh LOCAL=. No cell is rebuilt: restore_2820.py (no --build) sha-checks each cell's sources against its
# ledger record, finds its top module up to date (lake build --no-build) and packs its .olean/.ilean/.c outputs.
# usage: ATL=<the tree the cells were built in> JSD=<jaswal-sp4-data clone> LIST=<lines file type cid> LOCAL=<dir>
#        bash pack_local.sh       (R2820_ROOT as the lanes used; default the project folder)
# Run it before anything purges the tree (R2820_NOPURGE=1 on the lanes). Last line: PACKED <census> or PACK FAIL.
set -u
ATL=${ATL:?}; JSD=${JSD:?}; LIST=${LIST:?}; LOCAL=${LOCAL:?}
G=$(cd "$(dirname "$0")/.." && pwd); R=${R2820_ROOT:-/mnt/project-files/board-1215-sidework/BB7-rootb/c2820}
BAT=${BAT:-$LOCAL/.bat}
bash $G/final/fetch_batches.sh $R/ledger $JSD $BAT $LIST | tail -1 | grep -q '^BATCHES OK' || { echo "PACK FAIL batches"; exit 1; }
cd $ATL && python3 -I $G/restore_2820.py $R/ledger $BAT --list $LIST --pack $LOCAL > $LOCAL/pack_local.log 2>&1; rc=$?
tail -1 $LOCAL/pack_local.log
[ $rc = 0 ] && echo "PACKED $(tail -1 $LOCAL/pack_local.log)" || echo "PACK FAIL (see $LOCAL/pack_local.log)"
