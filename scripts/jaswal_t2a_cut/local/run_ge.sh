#!/bin/bash
# ge runner 1: finish T000_00m_j0_c0 (resume), then shard 0/3 of type 000 (helpers take 1/3, 2/3;
# brief HANDOFF_GE000_SHARD.md), then the easy types. Restart-safe.
cd /home/user/w
export THIN_CHUNK=1200 TPER=4 GEN_PAR=3 START_TRY=1
[ -f state/cells-v2/ge/000/T000_00m_j0_c0.done ] || RESUME=1 python3 -I gen/cell_driver.py ge 000 --only T000_00m_j0_c0
SKIP_RE=_000_jn_ SHARD=0/3 python3 -I gen/cell_driver.py ge 000
for T in 001 011 111; do SKIP_RE=_000_jn_ python3 -I gen/cell_driver.py ge $T; done
echo GEDONE
