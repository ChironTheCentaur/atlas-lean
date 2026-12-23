#!/bin/bash
# pc_drive.sh [NWORKERS] : launch NWORKERS drive.sh workers detached (setsid nohup) in WSL. Idempotent: if
# workers are running it does nothing; after a restart it resumes (finished charts and files are skipped).
# Memory: each worker runs one Lean process at a time, peak <= C2624_MEM_MB (default 5000) + ~1 GB.
H=${C2624_HOME:-/root/c2624w}; NW=${1:-2}
pgrep -f "c2624/drive.sh" >/dev/null && { echo "already running"; exit 0; }
export PATH=$HOME/.elan/bin:$PATH C2624_DEP=$H/dep/sphere-packing-dimension-4-data C2624_A=$H/atlas-lean \
  PY=$H/d4env/bin/python C2624_KEEP=${C2624_KEEP:-none}
mkdir -p $H/run/logs
for w in $(seq 0 $((NW-1))); do
  nohup setsid bash $H/atlas-lean/scripts/c2624/drive.sh $H/run $w $NW >> $H/run/logs/worker.$w.out 2>&1 < /dev/null &
  echo "worker $w pid $!"
done
