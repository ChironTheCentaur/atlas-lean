#!/bin/bash
# drive.sh RUN WORKER NWORKERS : run job.py steps over the 28 c2624 files until all are finished.
# Restart-proof: a file is finished when RUN/res/<file>.charts.tsv ends with END; every step resumes from the
# last recorded chart (job.py), so relaunching after a restart loses at most the chart in progress
# (the longest measured chart is ~10 min). Workers split the files by a fixed order (heaviest first) modulo
# NWORKERS and also take a lock per file, so two workers never run the same file.
# Environment as for job.py (C2624_DEP, C2624_A), plus PY (python with python-flint 0.8.0).
set -u
RUN=$1; W=${2:-0}; NW=${3:-1}; T=$(cd "$(dirname "$0")" && pwd)
PY=${PY:-python3}; mkdir -p "$RUN/locks" "$RUN/logs"
# heaviest first (cost model of REPORT.md section 4), so the long files start early
FILES="pole_2.484-2.493552 slice_2.385-2.400 slice_2.31-2.318 slice_2.30-2.31 slice_2.400-2.420
slice_2.33-2.355 slice_2.420-2.430 slice_2.318-2.33 slice_2.355-2.385 slice_2.440-2.445 pole_2.480-2.484
slice_2.430-2.440 slice_2.275-2.30 pole_2.474-2.480 pole_2.470-2.474 pole_2.466-2.470 pole_2.460-2.466
pole_2.455-2.460 slice_2.25-2.275 pole_2.430-2.440 pole_2.450-2.455 slice_2.115246-2.25 pole_2.445-2.450
pole_2.420-2.430 pole_2.440-2.445 pole_2.410-2.420 pole_2.385-2.398 pole_2.398-2.410"
[ "$(echo $FILES | wc -w)" = 28 ] || { echo "file list is not 28"; exit 1; }
i=0
for f in $FILES; do
  i=$((i+1)); [ $(( (i-1) % NW )) -eq "$W" ] || continue
  while ! tail -1 "$RUN/res/$f.charts.tsv" 2>/dev/null | grep -q '^END'; do
    ( flock -n 9 || exit 4
      echo "$(date -u +%FT%TZ) start $f" >> "$RUN/logs/drive.$W.log"
      $PY -I -B "$T/job.py" "$RUN" "$f" 2700 >> "$RUN/logs/$f.log" 2>&1
      echo "$(date -u +%FT%TZ) step $f rc=$?" >> "$RUN/logs/drive.$W.log"
    ) 9> "$RUN/locks/$f.lock"
    rc=$?
    [ $rc -eq 4 ] && break                     # another worker holds this file
    tail -1 "$RUN/logs/drive.$W.log" | grep -q 'rc=1$' && { echo "$f failed, see logs/$f.log"; break; }
  done
done
echo "$(date -u +%FT%TZ) worker $W done" >> "$RUN/logs/drive.$W.log"
