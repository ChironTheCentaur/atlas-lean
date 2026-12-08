#!/usr/bin/env bash
# Turnkey Wave 1C Final SDPB Dispatch for P46-C2b-7 (3D Ising Closed 2D Island).
#
# Closes the ONLY 4 remaining uncovered regions (final 2.78% Bottom + 1.44% Left Slab):
#   1. left_m7_b_b : [0.5120, 0.5150] x [1.3350, 1.3800]
#   2. bot_b5_a    : [0.5170, 0.5184] x [1.3750, 1.3840]  (replaces tight bot_b5_L11 cancel=475)
#   3. bot_b5_b    : [0.5170, 0.5184] x [1.3840, 1.3920]
#   4. bot_b6      : [0.5170, 0.5184] x [1.3920, 1.4000]  (bottom island edge de=1.4000)
#   5. left_m9_a   : [0.5150, 0.5170] x [1.3600, 1.3850]  (left island edge ds=0.5170)
#   6. left_m9_b   : [0.5150, 0.5170] x [1.3850, 1.4100]  (left island corner, L=15)
#
# Enforces upfront SDPB margin gates before accepting any box:
#   min_iso_eig_5x5 >= 5e-5, min_even_corner_eig >= 1e-4, min_id_val_5x5 >= 0.1,
#   cancel_ratio_center <= 200, cone_p0 >= 48.
# Auto-escalates from L=11 to L=15 if an L=11 solve misses the margin gate.
#
# Usage:
#   bash wave1c_sdpb_dispatch.sh [--cores 12] [--work-dir ./p46c1_work] [--push] [--only tag1,tag2]
set -euo pipefail

CORES="${CORES:-$(nproc)}"
WORK_DIR="${WORK_DIR:-./p46c1_work}"
REPO_DIR="${REPO_DIR:-$(pwd)}"
CONE_P0=48
ISO_GRID=5
DUALITY_GAP="0.25"
DO_PUSH=0
ONLY=""

MIN_ISO="5e-5"
MIN_EVEN="1e-4"
MIN_ID="0.1"
MAX_CANCEL="200.0"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --cores) CORES="$2"; shift 2 ;;
    --work-dir) WORK_DIR="$2"; shift 2 ;;
    --repo-dir) REPO_DIR="$2"; shift 2 ;;
    --cone-p0) CONE_P0="$2"; shift 2 ;;
    --iso-grid) ISO_GRID="$2"; shift 2 ;;
    --duality-gap) DUALITY_GAP="$2"; shift 2 ;;
    --only) ONLY="$2"; shift 2 ;;
    --push) DO_PUSH=1; shift ;;
    -h|--help) sed -n '2,25p' "$0"; exit 0 ;;
    *) echo "Unknown argument: $1" >&2; exit 2 ;;
  esac
done

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RUNNER="$SCRIPT_DIR/p46c1_phase_a.py"
if [[ ! -f "$RUNNER" ]]; then
  echo "ERROR: p46c1_phase_a.py not found at $RUNNER" >&2
  exit 1
fi

mkdir -p "$WORK_DIR"

# Format: tag|s_lo|s_hi|e_lo|e_hi|lambdas_space_sep
BOXES=(
  "left_m7_b_b|0.5120|0.5150|1.3350|1.3800|11 15"
  "bot_b5_a|0.5170|0.5184|1.3750|1.3840|11 15"
  "bot_b5_b|0.5170|0.5184|1.3840|1.3920|11 15"
  "bot_b6|0.5170|0.5184|1.3920|1.4000|11 15"
  "left_m9_a|0.5150|0.5170|1.3600|1.3850|11 15"
  "left_m9_b|0.5150|0.5170|1.3850|1.4100|15"
)

check_gate() {
  local jpath="$1"
  python3 - "$jpath" "$MIN_ISO" "$MIN_EVEN" "$MIN_ID" "$MAX_CANCEL" <<'PY'
import json, sys
p, min_iso, min_even, min_id, max_cancel = (
    sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
)
d = json.load(open(p, "r", encoding="utf-8"))
ec = d.get("exact_check_220bit") or {}
verdict = d.get("verdict")
iso = float(ec.get("min_iso_eig_5x5", -1.0))
even = float(ec.get("min_even_corner_eig", -1.0))
idv = float(ec.get("min_id_val_5x5", -1.0))
cancel = float(ec.get("cancel_ratio_center", 1e30))
ok = (
    verdict == "EXCLUDED"
    and iso >= min_iso
    and even >= min_even
    and idv >= min_id
    and cancel <= max_cancel
)
print(
    f"  GATE {'PASS' if ok else 'FAIL'} ({p}): verdict={verdict} "
    f"min_iso={iso:.2e} min_even={even:.2e} min_id={idv:.3f} cancel={cancel:.1f}"
)
sys.exit(0 if ok else 1)
PY
}

should_run() {
  local tag="$1"
  [[ -z "$ONLY" ]] && return 0
  IFS=',' read -r -a wanted <<< "$ONLY"
  for w in "${wanted[@]}"; do
    [[ "$w" == "$tag" ]] && return 0
  done
  return 1
}

PASSED_JSONS=()
FAILED_TAGS=()

for entry in "${BOXES[@]}"; do
  IFS='|' read -r tag s_lo s_hi e_lo e_hi lams <<< "$entry"
  if ! should_run "$tag"; then
    continue
  fi
  echo ""
  echo "================================================================"
  echo "[wave1c] Box $tag: [$s_lo, $s_hi] x [$e_lo, $e_hi] (try L in: $lams)"
  echo "================================================================"
  box_ok=0
  for L in $lams; do
    out_json="$WORK_DIR/${tag}_L${L}.json"
    if [[ -f "$out_json" ]] && check_gate "$out_json"; then
      echo "[wave1c] Already GREEN on disk: $out_json"
      PASSED_JSONS+=("$out_json")
      box_ok=1
      break
    fi
    echo "[wave1c] Solving $tag at L=$L (cores=$CORES, p0=$CONE_P0, iso_grid=$ISO_GRID)..."
    if python3 "$RUNNER" \
      --lambda "$L" \
      --cores "$CORES" \
      --work-dir "$WORK_DIR" \
      --cert-mode \
      --cone-p0 "$CONE_P0" \
      --duality-gap "$DUALITY_GAP" \
      --box-iso-grid "$ISO_GRID" \
      --box-rect "$tag" "$s_lo" "$s_hi" "$e_lo" "$e_hi"; then
      if [[ -f "$out_json" ]] && check_gate "$out_json"; then
        PASSED_JSONS+=("$out_json")
        box_ok=1
        break
      else
        echo "[wave1c] $tag at L=$L missed upfront margin gate; escalating if higher L available."
      fi
    else
      echo "[wave1c] $tag at L=$L solver exited non-zero; escalating if higher L available."
    fi
  done
  if (( box_ok == 0 )); then
    FAILED_TAGS+=("$tag")
  fi
done

echo ""
echo "==================== WAVE 1C SDPB SUMMARY ======================"
echo "PASSED (${#PASSED_JSONS[@]}): ${PASSED_JSONS[*]:-none}"
echo "FAILED (${#FAILED_TAGS[@]}): ${FAILED_TAGS[*]:-none}"

if (( DO_PUSH == 1 && ${#PASSED_JSONS[@]} > 0 )); then
  echo "[wave1c] Pushing ${#PASSED_JSONS[@]} GREEN JSONs to origin/data/p46c1-cert-results..."
  TMP_WT="$(mktemp -d)"
  trap 'git -C "$REPO_DIR" worktree remove -f "$TMP_WT" 2>/dev/null || rm -rf "$TMP_WT"' EXIT
  git -C "$REPO_DIR" fetch origin "+refs/heads/data/p46c1-cert-results:refs/remotes/origin/data/p46c1-cert-results"
  git -C "$REPO_DIR" worktree add --detach "$TMP_WT" origin/data/p46c1-cert-results
  mkdir -p "$TMP_WT/p46c1_results/phase_b"
  for jp in "${PASSED_JSONS[@]}"; do
    cp -f "$jp" "$TMP_WT/p46c1_results/phase_b/$(basename "$jp")"
  done
  git -C "$TMP_WT" add p46c1_results/phase_b/*.json
  if ! git -C "$TMP_WT" diff --cached --quiet; then
    git -C "$TMP_WT" commit -m "data(p46c1): add Wave 1C final boxes ($(for jp in "${PASSED_JSONS[@]}"; do basename "$jp" .json; done | paste -sd,))"
    git -C "$TMP_WT" push origin HEAD:refs/heads/data/p46c1-cert-results
    echo "[wave1c] Pushed to origin/data/p46c1-cert-results!"
  else
    echo "[wave1c] No new JSON changes to push."
  fi
fi

(( ${#FAILED_TAGS[@]} == 0 ))
