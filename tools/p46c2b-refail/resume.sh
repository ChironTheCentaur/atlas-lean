#!/bin/bash
# usage: resume.sh <work_dir> <tag> s_lo s_hi e_lo e_hi
W=$1; TAG=$2; shift 2
D=$W/${TAG}_L11
docker run --rm --shm-size=2g -e OMP_NUM_THREADS=1 -e OPENBLAS_NUM_THREADS=1 -v $D:/work bootstrapcollaboration/sdpb:3.1.0 \
  mpirun --allow-run-as-root --oversubscribe -n 2 sdpb --precision=512 --sdpDir=/work/sdp --outDir=/work/out \
  --writeSolution=x,y,z --noFinalCheckpoint --maxIterations=500 --dualErrorThreshold=1e-30 --dualityGapThreshold=0.25 \
  --primalErrorThreshold=1e-6 --checkpointInterval=900
python3 -I /home/user/w/sdpbtools/p46c1_phase_a.py --lambda 11 --cores 2 --work-dir $W --cert-mode \
  --cone-p0 48 --duality-gap 0.25 --box-iso-grid 5 --verify-only --box-rect $TAG "$@"
ls -l $W/results/${TAG}_L11.json
