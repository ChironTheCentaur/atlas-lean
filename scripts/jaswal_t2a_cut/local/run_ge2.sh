#!/bin/bash
# second ge runner: 111, 011 (rerun pass picks up cells that failed on the full disk), then 001 shard 0/2 (shard 1/2 = helper thread 1)
cd /home/user/w
export THIN_CHUNK=1200 TPER=4 GEN_PAR=2
for T in 111 011; do SKIP_RE=_000_jn_ python3 -I gen/cell_driver.py ge $T; done
SKIP_RE=_000_jn_ SHARD=0/2 python3 -I gen/cell_driver.py ge 001
echo GE2DONE
