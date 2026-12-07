#!/bin/sh
set -eu

CORES="${CORES:-12}"
LAMBDA="${LAMBDA:-15}"
PRECISION="${PRECISION:-512}"
SDPB_IMAGE="${SDPB_IMAGE:-bootstrapcollaboration/sdpb:3.1.0}"
PY_IMAGE="${PY_IMAGE:-python:3.12-slim}"
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
WORK_DIR="${WORK_DIR:-$HOME/p46c1_work}"

CERT_MODE="${CERT_MODE:-0}"
DUALITY_GAP="${DUALITY_GAP:-0.25}"
CONE_P0="${CONE_P0:-60}"
ISO_HS="${ISO_HS:-0.00005}"
ISO_HE="${ISO_HE:-0.0005}"
BOX_ISO_GRID="${BOX_ISO_GRID:-3}"
RADIAL_ORDER="${RADIAL_ORDER:-68}"
POLE_ORDER="${POLE_ORDER:-18}"
DENSE_SPINS="${DENSE_SPINS:-0}"
POINTS_LIST="${POINTS_LIST:-}"
CUSTOM_POINT="${CUSTOM_POINT:-}"
SINGLE_STRIP="${SINGLE_STRIP:-}"
BOX_RECT="${BOX_RECT:-}"
SKIP_SELF_TEST="${SKIP_SELF_TEST:-0}"

EXTRA_PY_FLAGS="--radial-order ${RADIAL_ORDER} --pole-order ${POLE_ORDER} --box-iso-grid ${BOX_ISO_GRID}"
if [ "$CERT_MODE" = "1" ]; then
  EXTRA_PY_FLAGS="${EXTRA_PY_FLAGS} --cert-mode --duality-gap ${DUALITY_GAP} --cone-p0 ${CONE_P0} --iso-box ${ISO_HS} ${ISO_HE}"
elif [ "$DENSE_SPINS" = "1" ]; then
  EXTRA_PY_FLAGS="${EXTRA_PY_FLAGS} --dense-spins"
fi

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

echo "=== P46-C1 Runner (Lambda=${LAMBDA}, Precision=${PRECISION}, Cores=${CORES}, CertMode=${CERT_MODE}) ==="
echo "Work dir: ${WORK_DIR}"
if ! command -v python3 >/dev/null 2>&1; then
  echo "[0/4] Host python3 not found in WSL; pulling ${PY_IMAGE}..."
  docker pull "$PY_IMAGE"
fi

echo "[1/4] Pulling ${SDPB_IMAGE}..."
docker pull "$SDPB_IMAGE"

if [ "$SKIP_SELF_TEST" != "1" ]; then
  echo "[2/4] Built-in Lambda=3 Lean mixedCert1Alpha self-test (standard + cert_mode + single_strip + box_rect)..."
  run_py --verify-p9 --cores "$CORES"
else
  echo "[2/4] Skipping self-test (SKIP_SELF_TEST=1)."
fi

run_sdpb_on_dir() {
  TAG="$1"
  PDIR="$2"
  echo ">>> [${TAG}] Running pmp2sdp (${CORES} MPI ranks, precision=${PRECISION})..."
  docker run --rm --shm-size=2g \
    -e OMP_NUM_THREADS=1 -e OPENBLAS_NUM_THREADS=1 \
    -v "$PDIR:/work" "$SDPB_IMAGE" \
    mpirun --allow-run-as-root --oversubscribe -n "$CORES" \
    pmp2sdp --precision="$PRECISION" --input=/work/pmp.json --output=/work/sdp

  if command -v python3 >/dev/null 2>&1 && [ -f "$PDIR/sdp/pmp_info.json" ]; then
    python3 - "$PDIR/sdp/pmp_info.json" <<'PYEOF'
import json, sys
info = json.load(open(sys.argv[1]))
sc0s = [float(b["sampleScalings"][0]) for b in info if len(b.get("sampleScalings", [])) > 1]
if sc0s:
    mn, mx = min(sc0s), max(sc0s)
    print(f"[pmp2sdp check] {len(sc0s)} polynomial blocks: sampleScalings[0] in [{mn:.3e}, {mx:.3e}]")
    if mn < 1e-10:
        raise SystemExit(f"ERROR: sampleScalings[0] collapsed to {mn:.3e} (< 1e-10); aborting before sdpb!")
PYEOF
  fi

  echo ">>> [${TAG}] Running sdpb (${CORES} MPI ranks, precision=${PRECISION}, CertMode=${CERT_MODE})..."
  if [ "$CERT_MODE" = "1" ]; then
    docker run --rm --shm-size=2g \
      -e OMP_NUM_THREADS=1 -e OPENBLAS_NUM_THREADS=1 \
      -v "$PDIR:/work" "$SDPB_IMAGE" \
      mpirun --allow-run-as-root --oversubscribe -n "$CORES" \
      sdpb --precision="$PRECISION" \
        --sdpDir=/work/sdp \
        --outDir=/work/out \
        --writeSolution=x,y,z \
        --noFinalCheckpoint \
        --maxIterations=500 \
        --dualityGapThreshold="$DUALITY_GAP" \
        --primalErrorThreshold=1e-6 \
        --dualErrorThreshold=1e-30
  else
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
}

run_one_single() {
  TAG="$1"; SLO="$2"; SHI="$3"; ECUT="$4"
  CERT="$WORK_DIR/results/${TAG}_L${LAMBDA}.json"
  if [ -f "$CERT" ] && [ "${FORCE:-0}" != "1" ]; then
    echo "[skip] ${TAG} already complete (${CERT})"
    return 0
  fi
  PDIR="$WORK_DIR/${TAG}_L${LAMBDA}"
  mkdir -p "$PDIR"
  if [ -f "$PDIR/out/out.txt" ] && [ "${FORCE:-0}" != "1" ]; then
    echo "[resume] ${TAG} SDPB output already exists; skipping build/pmp2sdp/sdpb..."
  else
    rm -rf "$PDIR/pmp.json" "$PDIR/sdp" "$PDIR/out" "$PDIR/ck"
    echo ""
    echo ">>> [SINGLE ${TAG}] Building pmp.json ([${SLO},${SHI}] x [${ECUT},inf), Lambda=${LAMBDA})..."
    # shellcheck disable=SC2086
    run_py --lambda "$LAMBDA" --precision "$PRECISION" --cores "$CORES" $EXTRA_PY_FLAGS --build-only --force --single-strip "$TAG" "$SLO" "$SHI" "$ECUT"
    run_sdpb_on_dir "$TAG" "$PDIR"
  fi
  echo ">>> [SINGLE ${TAG}] Verifying output & rounding 220-bit rational certificate..."
  # shellcheck disable=SC2086
  run_py --lambda "$LAMBDA" --precision "$PRECISION" $EXTRA_PY_FLAGS --verify-only --force --single-strip "$TAG" "$SLO" "$SHI" "$ECUT"
}

run_one_box() {
  TAG="$1"; SLO="$2"; SHI="$3"; ELO="$4"; EHI="$5"
  CERT="$WORK_DIR/results/${TAG}_L${LAMBDA}.json"
  if [ -f "$CERT" ] && [ "${FORCE:-0}" != "1" ]; then
    echo "[skip] ${TAG} already complete (${CERT})"
    return 0
  fi
  PDIR="$WORK_DIR/${TAG}_L${LAMBDA}"
  mkdir -p "$PDIR"
  if [ -f "$PDIR/out/out.txt" ] && [ "${FORCE:-0}" != "1" ]; then
    echo "[resume] ${TAG} SDPB output already exists; skipping build/pmp2sdp/sdpb..."
  else
    rm -rf "$PDIR/pmp.json" "$PDIR/sdp" "$PDIR/out" "$PDIR/ck"
    echo ""
    echo ">>> [BOX ${TAG}] Building pmp.json ([${SLO},${SHI}] x [${ELO},${EHI}], Lambda=${LAMBDA})..."
    # shellcheck disable=SC2086
    run_py --lambda "$LAMBDA" --precision "$PRECISION" --cores "$CORES" $EXTRA_PY_FLAGS --build-only --force --box-rect "$TAG" "$SLO" "$SHI" "$ELO" "$EHI"
    run_sdpb_on_dir "$TAG" "$PDIR"
  fi
  echo ">>> [BOX ${TAG}] Verifying output & rounding 220-bit rational certificate..."
  # shellcheck disable=SC2086
  run_py --lambda "$LAMBDA" --precision "$PRECISION" $EXTRA_PY_FLAGS --verify-only --force --box-rect "$TAG" "$SLO" "$SHI" "$ELO" "$EHI"
}

run_one_point() {
  TAG="$1"
  CUSTOM_DS="${2:-}"
  CUSTOM_DE="${3:-}"
  CERT="$WORK_DIR/results/${TAG}_L${LAMBDA}.json"
  if [ -f "$CERT" ] && [ "${FORCE:-0}" != "1" ]; then
    echo "[skip] ${TAG} already complete (${CERT})"
    return 0
  fi

  PDIR="$WORK_DIR/${TAG}_L${LAMBDA}"
  mkdir -p "$PDIR"

  if [ -f "$PDIR/out/out.txt" ] && [ "${FORCE:-0}" != "1" ]; then
    echo "[resume] ${TAG} SDPB output already exists (${PDIR}/out/out.txt); skipping build/pmp2sdp/sdpb..."
  else
    rm -rf "$PDIR/pmp.json" "$PDIR/sdp" "$PDIR/out" "$PDIR/ck"
    echo ""
    echo ">>> [${TAG}] Building pmp.json (Lambda=${LAMBDA}, CertMode=${CERT_MODE}, ${CORES} workers)..."
    if [ -n "$CUSTOM_DS" ]; then
      # shellcheck disable=SC2086
      run_py --lambda "$LAMBDA" --precision "$PRECISION" --cores "$CORES" $EXTRA_PY_FLAGS --build-only --force --custom-point "$TAG" "$CUSTOM_DS" "$CUSTOM_DE"
    else
      # shellcheck disable=SC2086
      run_py --lambda "$LAMBDA" --precision "$PRECISION" --cores "$CORES" $EXTRA_PY_FLAGS --build-only --force --points "$TAG"
    fi
    run_sdpb_on_dir "$TAG" "$PDIR"
  fi

  echo ">>> [${TAG}] Verifying output & rounding 220-bit rational certificate..."
  if [ -n "$CUSTOM_DS" ]; then
    # shellcheck disable=SC2086
    run_py --lambda "$LAMBDA" --precision "$PRECISION" $EXTRA_PY_FLAGS --verify-only --force --custom-point "$TAG" "$CUSTOM_DS" "$CUSTOM_DE"
  else
    # shellcheck disable=SC2086
    run_py --lambda "$LAMBDA" --precision "$PRECISION" $EXTRA_PY_FLAGS --verify-only --force --points "$TAG"
  fi
}

if [ -n "$SINGLE_STRIP" ]; then
  # shellcheck disable=SC2086
  set -- $SINGLE_STRIP
  echo "[3/4] Running single-correlator strip: $1 ([$2, $3] x [$4, inf))"
  run_one_single "$1" "$2" "$3" "$4"
elif [ -n "$BOX_RECT" ]; then
  # shellcheck disable=SC2086
  set -- $BOX_RECT
  echo "[3/4] Running macroscopic box: $1 ([$2, $3] x [$4, $5])"
  run_one_box "$1" "$2" "$3" "$4" "$5"
elif [ -n "$CUSTOM_POINT" ]; then
  # shellcheck disable=SC2086
  set -- $CUSTOM_POINT
  echo "[3/4] Running custom point: $1 ($2, $3)"
  run_one_point "$1" "$2" "$3"
else
  if [ -n "$POINTS_LIST" ]; then
    POINTS="$POINTS_LIST"
  else
    POINTS="$(run_py --list-points)"
  fi
  echo "[3/4] Running points: $(echo "$POINTS" | tr '\n' ' ')"
  for TAG in $POINTS; do
    run_one_point "$TAG"
  done
fi

echo ""
echo "[4/4] Rebuilding summary..."
# shellcheck disable=SC2086
run_py --lambda "$LAMBDA" --precision "$PRECISION" $EXTRA_PY_FLAGS --verify-only
echo "=== DONE! Summary saved at: ${WORK_DIR}/results/phase_a_summary_L${LAMBDA}.json ==="
cat "${WORK_DIR}/results/phase_a_summary_L${LAMBDA}.json"
