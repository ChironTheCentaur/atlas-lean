#!/bin/sh
set -eu

CORES="${CORES:-12}"
LAMBDA="${LAMBDA:-15}"
PRECISION="${PRECISION:-512}"
SDPB_IMAGE="${SDPB_IMAGE:-bootstrapcollaboration/sdpb:3.1.0}"
PY_IMAGE="${PY_IMAGE:-python:3.12-slim}"
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
WORK_DIR="${WORK_DIR:-$HOME/p46c1_work}"

mkdir -p "$WORK_DIR/results"

run_py() {
  if command -v python3 >/dev/null 2>&1; then
    python3 "$SCRIPT_DIR/p46c1_phase_a.py" --work-dir "$WORK_DIR" "$@"
  else
    docker run --rm \
      --shm-size=1g \
      -v "$SCRIPT_DIR:/runner:ro" \
      -v "$WORK_DIR:/work" \
      "$PY_IMAGE" \
      python3 /runner/p46c1_phase_a.py --work-dir /work "$@"
  fi
}

echo "=== P46-C1 Phase A (Lambda=${LAMBDA}, Precision=${PRECISION}, Cores=${CORES}) ==="
echo "Work dir: ${WORK_DIR}"
if ! command -v python3 >/dev/null 2>&1; then
  echo "[0/4] Host python3 not found in WSL; pulling ${PY_IMAGE}..."
  docker pull "$PY_IMAGE"
fi

echo "[1/4] Pulling ${SDPB_IMAGE}..."
docker pull "$SDPB_IMAGE"

echo "[2/4] Built-in Lambda=3 Lean mixedCert1Alpha self-test..."
run_py --verify-p9 --cores "$CORES"

POINTS="$(run_py --list-points)"
echo "[3/4] Running Phase A points: $(echo "$POINTS" | tr '\n' ' ')"
for TAG in $POINTS; do
  CERT="$WORK_DIR/results/${TAG}_L${LAMBDA}.json"
  if [ -f "$CERT" ] && [ "${FORCE:-0}" != "1" ]; then
    echo "[skip] ${TAG} already complete (${CERT})"
    continue
  fi

  PDIR="$WORK_DIR/${TAG}_L${LAMBDA}"
  mkdir -p "$PDIR"

  if [ -f "$PDIR/out/out.txt" ] && [ "${FORCE:-0}" != "1" ]; then
    echo "[resume] ${TAG} SDPB output already exists (${PDIR}/out/out.txt); skipping build/pmp2sdp/sdpb..."
  else
    echo ""
    echo ">>> [${TAG}] Building pmp.json (Lambda=${LAMBDA}, ${CORES} workers)..."
    run_py --lambda "$LAMBDA" --precision "$PRECISION" --cores "$CORES" --build-only --points "$TAG"

    echo ">>> [${TAG}] Running pmp2sdp (${CORES} MPI ranks, precision=${PRECISION})..."
    docker run --rm --shm-size=2g \
      -e OMP_NUM_THREADS=1 -e OPENBLAS_NUM_THREADS=1 \
      -v "$PDIR:/work" "$SDPB_IMAGE" \
      mpirun --allow-run-as-root --oversubscribe -n "$CORES" \
      pmp2sdp --precision="$PRECISION" --input=/work/pmp.json --output=/work/sdp

    echo ">>> [${TAG}] Running sdpb (${CORES} MPI ranks, precision=${PRECISION})..."
    docker run --rm --shm-size=2g \
      -e OMP_NUM_THREADS=1 -e OPENBLAS_NUM_THREADS=1 \
      -v "$PDIR:/work" "$SDPB_IMAGE" \
      mpirun --allow-run-as-root --oversubscribe -n "$CORES" \
      sdpb --precision="$PRECISION" \
        --sdpDir=/work/sdp \
        --outDir=/work/out \
        --findPrimalFeasible \
        --findDualFeasible \
        --detectPrimalFeasibleJump \
        --detectDualFeasibleJump \
        --writeSolution=x,y,z \
        --noFinalCheckpoint \
        --maxIterations=500 \
        --primalErrorThreshold=1e-30 \
        --dualErrorThreshold=1e-30
  fi

  echo ">>> [${TAG}] Verifying output & rounding 220-bit rational certificate..."
  run_py --lambda "$LAMBDA" --precision "$PRECISION" --verify-only --points "$TAG"
done

echo ""
echo "[4/4] Rebuilding Phase A summary..."
run_py --lambda "$LAMBDA" --precision "$PRECISION" --verify-only
echo "=== DONE! Summary saved at: ${WORK_DIR}/results/phase_a_summary_L${LAMBDA}.json ==="
cat "${WORK_DIR}/results/phase_a_summary_L${LAMBDA}.json"
