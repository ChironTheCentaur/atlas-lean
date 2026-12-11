#!/usr/bin/env bash
# Two L=15 test leaves from bot_b6_top2_L15 (data branch bde63df), to time one L=15 leaf end to end.
# Usage on a GCP worker:  bash run_l15_test_leaves.sh [GCS_DEST]   (runs detached; ~8 h)
set -euo pipefail
W=$HOME/l15test; mkdir -p "$W"; cd "$W"
BR=claude/project-thread-krefv7
[ -d atlas-lean ] || git clone -q --depth 1 --branch "$BR" https://github.com/ChironTheCentaur/atlas-lean.git
EM=$W/atlas-lean/p46c2b_emitters
mkdir -p pb
curl -sSfL -o pb/bot_b6_top2_L15.json \
  https://raw.githubusercontent.com/ChironTheCentaur/atlas-lean/bde63df/p46c1_results/phase_b/bot_b6_top2_L15.json
sha256sum pb/bot_b6_top2_L15.json | tee cert.sha256
DEST=${1:-}
cat > job.sh <<JOB
cd $W
date -u +%FT%TZ > started.txt
/usr/bin/time -v python3 -I $EM/l15test/run_boxes.py $EM $EM/l15test/boxes_top2.json --group wave1c \
  --phase-b-dir $W/pb --out-dir $W/out/Criticality --manifest-dir $W/out --workers 2 --max-bisect-depth 4 \
  > run.log 2>&1; echo "exit=\$?" >> run.log
date -u +%FT%TZ > finished.txt
ls out/Criticality | wc -l > nmods.txt
tar czf l15test_result.tgz run.log started.txt finished.txt nmods.txt cert.sha256 out
[ -n "$DEST" ] && gsutil -q cp l15test_result.tgz "$DEST/" || true
JOB
nohup nice -n 5 bash job.sh > job.out 2>&1 < /dev/null &
echo "launched pid $! in $W (log: $W/run.log)"
