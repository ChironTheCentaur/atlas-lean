#!/bin/bash
# Planted check for the PC's `only` mode: mark one LIGHT cell .big in a scratch ROOT and confirm work.py builds it
# (a ledger record with every module's sha) and only then writes the unit's .complete. Before 2026-12-25 the kit
# skipped every .big cell in `only` mode and still marked its unit complete: this check printed RED.
# usage: plant_only_big.sh [SCRATCH]   (~7 min; ATLAS as for work.py)
set -u; GEN=$(cd "$(dirname "$0")" && pwd); T=${1:-/tmp/r2820_plant_only}; C=T111_00m_j0_c0
rm -rf -- "${T:?}"; mkdir -p $T/root/cells/F28_20_m8/111 $T/root/ledger $T/w
echo "planted: a light cell marked .big" > $T/root/cells/F28_20_m8/111/$C.big
R2820_UNITS=$C R2820_ROOT=$T/root R2820_WORK=$T/w python3 -I $GEN/work.py 0 1 only F28_20_m8:111 > $T/run.log 2>&1
n=$(cat $T/root/ledger/*.jsonl 2>/dev/null | python3 -c "import sys,json;print(sum(1 for l in sys.stdin if json.loads(l)['cid']=='$C' and len(json.loads(l)['sha'])>=3))")
if [ "$n" = 1 ] && [ -e $T/root/dump/F28_20_m8/111/$C.complete ]; then echo "GREEN: planted .big cell built ($n record)"; else echo "RED: planted .big cell not built (records=$n)"; exit 1; fi
