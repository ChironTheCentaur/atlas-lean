#!/bin/bash
# pc_status.sh : coverage table of the run so far (report.py) + workers alive; read-only.
H=${C2624_HOME:-/root/c2624w}
pgrep -fa "c2624/drive.sh" | sed 's/^/running: /'
$H/d4env/bin/python -I -B $H/atlas-lean/scripts/c2624/report.py $H/run $H/atlas-lean/scripts/c2624/census
