#!/bin/bash
# supervisor on the frozen 18-way split: rerun worker K until a pass has no DUMPFAIL and no FAIL line (max 6 passes)
export PATH=$HOME/.elan/bin:$PATH
K=$1; W=$2; R=/mnt/project-files/board-1215-sidework/BB7-rootb/c2820
for pass in 1 2 3 4 5 6; do
  L=$R/logs/worker$(printf %02d $K)of18.sup$pass.log
  env ATLAS=/home/user/atlas-lean R2820_ROOT=$R R2820_WORK=$W R2820_SPLIT=${R2820_SPLITFILE:-$R/split18.json} python3 /home/user/atlas-lean/scripts/jaswal_rootb_cut/work.py $K 18 skip F28_20_m8:000,001,011,111 F28_20_m7:000,001,011,111 F28_20_m6:000,001,011,111 >> $L 2>&1
  grep -q "DUMPFAIL\| FAIL " $L || break
done
