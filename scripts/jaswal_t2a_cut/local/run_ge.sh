#!/bin/bash
# ge cut cells, one runner: every type in turn (driver skips finished cells; restart-safe).
# Thin ge cells need the 2M-box pass; tree chunks of 1200 boxes, 4 per module, keep a tree module under ~6 GB.
cd /home/user/w
export THIN_CHUNK=1200 TPER=4 GEN_PAR=3 START_TRY=1
for T in 000 001 011 111; do SKIP_RE=_000_jn_ python3 -I gen/cell_driver.py ge $T; done
echo GEDONE
