#!/bin/bash
# pc_drive.sh [TYPES]: launch the batch detached (setsid nohup) in WSL. Skips charts with done/ markers,
# so rerunning after a restart resumes. Default TYPES: the two triple types the cloud is not running.
H=${C2725_HOME:-/root/c2725w}
pgrep -f "run/tools/drive.py" >/dev/null && { echo "already running"; exit 0; }
export C2725_HOME=$H C2725_A=$H/atlas-lean C2725_GIT=$H/results
nohup setsid python3 -I $H/run/tools/drive.py $H/run --types "${1:-0,0,1;0,1,1}" >> $H/run/logs/drive.out 2>&1 < /dev/null &
echo "driver pid $!"
