#!/usr/bin/env bash
# Turnkey GCP multi-core runner for P46-C2b-7 (3D Ising Closed 2D Island).
#
# Phase 1 (--mode emit):
#   Runs 40-64-way parallel pure-Python Lean certificate emission on the 9 ready
#   non-overlapping mixed boxes (groups: botb, m5, m7, m8) and immediately pushes
#   each standalone branch `staging/p46c2b-gcp-<group>` to GitHub.
#
# Phase 2 (--mode build):
#   Warms Mathlib + shared base certs via `lake exe cache get`, then runs parallel
#   pure-kernel `lake build` on unclaimed staging batches (`batch2b`, `batch3a`,
#   optional `batch3b`) plus freshly emitted `gcp-*` branches, pushing
#   `verified/p46c2b-<batch>` for each 100% GREEN (0 errors, 0 warnings) batch.
#
# Recommended GCP VM:
#   c3-standard-44 (44 vCPU, 176 GB RAM, 150 GB pd-ssd, Ubuntu 24.04)
#   or n2-standard-64 (64 vCPU, 256 GB RAM, 150 GB pd-ssd, Ubuntu 24.04)
#
# Example:
#   export GITHUB_TOKEN="ghp_..."
#   bash gcp_run_all.sh --mode all
set -euo pipefail

MODE="all"
GROUPS="botb m4 m5 m7 m8"
BATCHES=""
REPO="ChironTheCentaur/atlas-lean"
BASE_BRANCH="feat/p46c2b-capstone-island"
WORKDIR="${WORKDIR:-$HOME/atlas-gcp}"
EMIT_WORKERS="${EMIT_WORKERS:-$(nproc)}"
BUILD_JOBS=""
DO_PUSH=1

while [[ $# -gt 0 ]]; do
  case "$1" in
    --mode) MODE="$2"; shift 2 ;;
    --groups) GROUPS="$2"; shift 2 ;;
    --batches) BATCHES="$2"; shift 2 ;;
    --repo) REPO="$2"; shift 2 ;;
    --workdir) WORKDIR="$2"; shift 2 ;;
    --emit-workers) EMIT_WORKERS="$2"; shift 2 ;;
    --build-jobs) BUILD_JOBS="$2"; shift 2 ;;
    --no-push) DO_PUSH=0; shift ;;
    -h|--help)
      sed -n '2,25p' "$0"
      exit 0
      ;;
    *) echo "Unknown argument: $1" >&2; exit 2 ;;
  esac
done

NPROC="$(nproc)"
RAM_GB="$(awk '/MemTotal:/ {printf "%d", $2/1024/1024}' /proc/meminfo)"
if [[ -z "$BUILD_JOBS" ]]; then
  MAX_MEM_JOBS=$(( RAM_GB / 3 ))
  if (( MAX_MEM_JOBS < 1 )); then MAX_MEM_JOBS=1; fi
  if (( MAX_MEM_JOBS < NPROC )); then BUILD_JOBS="$MAX_MEM_JOBS"; else BUILD_JOBS="$NPROC"; fi
fi

echo "================================================================"
echo "P46-C2b-7 GCP Runner | mode=$MODE | nproc=$NPROC | RAM=${RAM_GB}GB"
echo "  emit_workers=$EMIT_WORKERS | build_jobs=$BUILD_JOBS | push=$DO_PUSH"
echo "  workdir=$WORKDIR | repo=$REPO"
echo "================================================================"

mkdir -p "$WORKDIR"/{manifests,logs}

# 1. Install minimal system prerequisites if missing
NEED_PKGS=()
for cmd in git curl python3 jq zstd; do
  if ! command -v "$cmd" >/dev/null 2>&1; then
    NEED_PKGS+=("$cmd")
  fi
done
if (( ${#NEED_PKGS[@]} > 0 )); then
  echo "[setup] Installing system packages: ${NEED_PKGS[*]}"
  sudo apt-get update -qq
  sudo apt-get install -y -qq "${NEED_PKGS[@]}"
fi

# 2. Configure GitHub authentication (supports GITHUB_TOKEN / GH_TOKEN / existing gh or SSH)
TOKEN="${GITHUB_TOKEN:-${GH_TOKEN:-}}"
if [[ -n "$TOKEN" ]]; then
  ASKPASS="$WORKDIR/.git_askpass.sh"
  cat > "$ASKPASS" <<'EOF'
#!/usr/bin/env bash
case "$1" in
  *Username*) echo "x-access-token" ;;
  *Password*) echo "${GITHUB_TOKEN:-${GH_TOKEN:-}}" ;;
esac
EOF
  chmod 700 "$ASKPASS"
  export GIT_ASKPASS="$ASKPASS"
  export GIT_TERMINAL_PROMPT=0
  CLONE_URL="https://github.com/${REPO}.git"
else
  CLONE_URL="https://github.com/${REPO}.git"
  if command -v gh >/dev/null 2>&1 && gh auth status >/dev/null 2>&1; then
    gh auth setup-git >/dev/null 2>&1 || true
  fi
fi

# 3. Clone or update atlas-lean on base branch
REPO_DIR="$WORKDIR/atlas-lean"
if [[ ! -d "$REPO_DIR/.git" ]]; then
  echo "[git] Cloning $REPO ($BASE_BRANCH)..."
  git clone --branch "$BASE_BRANCH" --single-branch "$CLONE_URL" "$REPO_DIR"
else
  echo "[git] Updating $REPO_DIR..."
fi

cd "$REPO_DIR"
git config user.name "${GIT_AUTHOR_NAME:-P46-C2b GCP Worker}"
git config user.email "${GIT_AUTHOR_EMAIL:-gcp-worker@users.noreply.github.com}"

echo "[git] Fetching base, tools, Phase B JSONs, and staging branches..."
git fetch origin \
  "+refs/heads/${BASE_BRANCH}:refs/remotes/origin/${BASE_BRANCH}" \
  "+refs/heads/tools/p46c2b-emitters:refs/remotes/origin/tools/p46c2b-emitters" \
  "+refs/heads/data/p46c1-cert-results:refs/remotes/origin/data/p46c1-cert-results" \
  "+refs/heads/staging/p46c2b-*:refs/remotes/origin/staging/p46c2b-*"
git fetch origin \
  "+refs/heads/verified/p46c2b-*:refs/remotes/origin/verified/p46c2b-*" 2>/dev/null || true

BASE_SHA="$(git rev-parse "origin/${BASE_BRANCH}")"
git checkout -f "$BASE_SHA" >/dev/null 2>&1 || git checkout -B "$BASE_BRANCH" "$BASE_SHA"

CRIT_DIR="$REPO_DIR/PhyslibExt/CondensedMatter/IsingModel/Criticality"
EMIT_DIR="$WORKDIR/p46c2b_emitters"
PHASE_B_DIR="$WORKDIR/p46c1_results/phase_b"

# Extract latest emitters + plans + Phase B JSONs cleanly outside git working tree
rm -rf "$EMIT_DIR" "$WORKDIR/p46c1_results"
mkdir -p "$EMIT_DIR" "$WORKDIR/p46c1_results"
git archive "origin/tools/p46c2b-emitters" p46c2b_emitters | tar -x -C "$WORKDIR"
git archive "origin/data/p46c1-cert-results" p46c1_results/phase_b | tar -x -C "$WORKDIR"

# Helper: copy file only if missing or content differs (preserves Lean mtimes for .olean cache!)
sync_from_ref() {
  local ref="$1"
  local relpath="$2"
  local tmp="$WORKDIR/.tmp_sync"
  git show "${ref}:${relpath}" > "$tmp"
  if [[ ! -f "$REPO_DIR/$relpath" ]] || ! cmp -s "$tmp" "$REPO_DIR/$relpath"; then
    mkdir -p "$(dirname "$REPO_DIR/$relpath")"
    mv "$tmp" "$REPO_DIR/$relpath"
  else
    rm -f "$tmp"
  fi
}

# Sync byte-identical EqTableL9S25 and EqTableL11S35 from batch2b
sync_from_ref "origin/staging/p46c2b-emitted-batch2b" \
  "PhyslibExt/CondensedMatter/IsingModel/Criticality/Bootstrap3DEqTableL9S25.lean"
sync_from_ref "origin/staging/p46c2b-emitted-batch2b" \
  "PhyslibExt/CondensedMatter/IsingModel/Criticality/Bootstrap3DEqTableL11S35.lean"

# Helper: commit a clean standalone staging branch on top of BASE_SHA via temp GIT_INDEX_FILE
push_group_branch() {
  local group="$1"
  local manifest="$WORKDIR/manifests/gcp_manifest_${group}.json"
  local branch="staging/p46c2b-gcp-${group}"
  local tmp_idx="$WORKDIR/.git_index_${group}"
  rm -f "$tmp_idx"

  GIT_INDEX_FILE="$tmp_idx" git read-tree "$BASE_SHA"

  mapfile -t EQ_MODS < <(jq -r '.eq_tables_required[]' "$manifest")
  mapfile -t MODS < <(jq -r '.modules[]' "$manifest")
  local rel_files=()
  for m in "${EQ_MODS[@]}" "${MODS[@]}"; do
    rel_files+=("PhyslibExt/CondensedMatter/IsingModel/Criticality/${m}.lean")
  done

  for rel in "${rel_files[@]}"; do
    local blob
    blob="$(git hash-object -w "$REPO_DIR/$rel")"
    GIT_INDEX_FILE="$tmp_idx" git update-index --add --cacheinfo 100644 "$blob" "$rel"
  done

  local tree
  tree="$(GIT_INDEX_FILE="$tmp_idx" git write-tree)"
  local n_mods="${#MODS[@]}"
  local msg="staging(p46c2b): GCP emit group ${group} (${n_mods} pure-kernel modules)"
  local commit
  commit="$(git commit-tree "$tree" -p "$BASE_SHA" -m "$msg")"
  rm -f "$tmp_idx"

  echo "[git] Committed $branch -> $commit (${n_mods} modules + ${#EQ_MODS[@]} eq tables)"
  if (( DO_PUSH == 1 )); then
    git push -f origin "${commit}:refs/heads/${branch}"
    echo "[git] Pushed origin/${branch}!"
  fi
}

# ==============================================================================
# PHASE 1: MULTI-CORE PYTHON EMISSION
# ==============================================================================
if [[ "$MODE" == "emit" || "$MODE" == "all" ]]; then
  echo ""
  echo "==================== PHASE 1: PARALLEL EMISSION ===================="
  for g in $GROUPS; do
    echo "[emit] Starting group '$g' with $EMIT_WORKERS workers..."
    python3 "$EMIT_DIR/gcp_parallel_bundle.py" \
      --group "$g" \
      --workers "$EMIT_WORKERS" \
      --out-dir "$CRIT_DIR" \
      --plans-dir "$EMIT_DIR/plans" \
      --phase-b-dir "$PHASE_B_DIR" \
      --manifest-dir "$WORKDIR/manifests" \
      2>&1 | tee "$WORKDIR/logs/emit_${g}.log"

    echo "[emit] Running scripts/check_copyright.py on emitted modules..."
    mapfile -t EMITTED_PATHS < <(
      jq -r --arg d "$CRIT_DIR" '.modules[] | "\($d)/\(.).lean"' "$WORKDIR/manifests/gcp_manifest_${g}.json"
    )
    python3 "$REPO_DIR/scripts/check_copyright.py" "${EMITTED_PATHS[@]}"

    push_group_branch "$g"
  done
  echo "==================== PHASE 1 COMPLETE =============================="
fi

# ==============================================================================
# PHASE 2: PARALLEL LEAN 4 PURE-KERNEL VERIFICATION
# ==============================================================================
if [[ "$MODE" == "build" || "$MODE" == "all" ]]; then
  echo ""
  echo "==================== PHASE 2: PARALLEL LEAN BUILD =================="

  export PATH="$HOME/.elan/bin:$PATH"
  if ! command -v lake >/dev/null 2>&1; then
    echo "[lean] Installing elan..."
    curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none
    export PATH="$HOME/.elan/bin:$PATH"
  fi

  echo "[lean] Fetching Mathlib cache..."
  lake exe cache get

  # Refresh remote staging/verified refs before picking build targets
  git fetch origin "+refs/heads/staging/p46c2b-*:refs/remotes/origin/staging/p46c2b-*"
  git fetch origin "+refs/heads/verified/p46c2b-*:refs/remotes/origin/verified/p46c2b-*" 2>/dev/null || true

  if [[ -z "$BATCHES" || "$BATCHES" == "all" ]]; then
    if [[ "$BATCHES" == "all" ]]; then
      BATCHES="batch1 batch2a batch2b batch3a"
    else
      BATCHES="batch2b batch3a"
    fi
    for b in batch3b batch3c; do
      if git rev-parse --verify "origin/staging/p46c2b-emitted-${b}" >/dev/null 2>&1; then
        BATCHES="$BATCHES $b"
      fi
    done
    for g in $GROUPS wave1c; do
      if [[ " $BATCHES " != *" gcp-${g} "* ]] && git rev-parse --verify "origin/staging/p46c2b-gcp-${g}" >/dev/null 2>&1; then
        BATCHES="$BATCHES gcp-${g}"
      fi
    done
  fi

  run_lake() {
    if (( BUILD_JOBS < NPROC )); then
      taskset -c "0-$((BUILD_JOBS - 1))" lake build --no-ansi "$@"
    else
      lake build --no-ansi "$@"
    fi
  }

  echo "[lean] Warming shared base certificates & EqTables (jobs=$BUILD_JOBS)..."
  run_lake \
    PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DEqTableL7 \
    PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DEqTableL9 \
    PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DEqTableL11 \
    PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DEqTableL15 \
    PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DEqTableL9S25 \
    PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DEqTableL11S35 \
    PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastKernelCert \
    PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHalfPoleSchurCert \
    PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFreeScalarSplitCert

  for b in $BATCHES; do
    ref=""
    if git rev-parse --verify "origin/staging/p46c2b-emitted-${b}" >/dev/null 2>&1; then
      ref="origin/staging/p46c2b-emitted-${b}"
    elif git rev-parse --verify "origin/staging/p46c2b-${b}" >/dev/null 2>&1; then
      ref="origin/staging/p46c2b-${b}"
    else
      echo "[build] SKIP '$b': remote staging branch not found"
      continue
    fi

    batch_sha="$(git rev-parse "$ref")"
    if git rev-parse --verify "origin/verified/p46c2b-${b}" >/dev/null 2>&1; then
      v_sha="$(git rev-parse "origin/verified/p46c2b-${b}")"
      if [[ "$v_sha" == "$batch_sha" ]]; then
        echo "[build] SKIP '$b': origin/verified/p46c2b-${b} already verified at $batch_sha"
        continue
      fi
    fi

    echo ""
    echo "[build] === Verifying batch '$b' ($ref @ ${batch_sha:0:10}) ==="
    mapfile -t CHANGED_FILES < <(
      git diff --name-only --diff-filter=AM "$BASE_SHA" "$batch_sha" -- \
        'PhyslibExt/CondensedMatter/IsingModel/Criticality/*.lean'
    )
    echo "[build] Syncing ${#CHANGED_FILES[@]} files (preserving unchanged mtimes)..."
    TARGETS=()
    for rel in "${CHANGED_FILES[@]}"; do
      sync_from_ref "$batch_sha" "$rel"
      mod="${rel%.lean}"
      mod="${mod//\//.}"
      TARGETS+=("$mod")
    done

    # Build in waves of 96 modules for crisp progress + bounded memory
    log_file="$WORKDIR/logs/build_${b}.log"
    : > "$log_file"
    wave_size=96
    total="${#TARGETS[@]}"
    failed=0
    for (( offset=0; offset<total; offset+=wave_size )); do
      wave=("${TARGETS[@]:offset:wave_size}")
      end=$(( offset + ${#wave[@]} ))
      echo "[build][$b] Wave ${offset}..${end}/${total}..."
      if ! run_lake "${wave[@]}" 2>&1 | tee -a "$log_file"; then
        failed=1
        break
      fi
    done

    if (( failed != 0 )); then
      echo "[build] FAILED on batch '$b'! See $log_file" >&2
      exit 1
    fi

    # Check for any warnings in build log
    warn_cnt="$(grep -cE '(^warning:|warning: )' "$log_file" || true)"
    echo "[build] Batch '$b' GREEN (${total} modules, ${warn_cnt} warnings)!"
    if (( warn_cnt > 0 )); then
      echo "[build] WARNING: non-zero warnings in $log_file; refusing to tag verified!" >&2
      grep -E '(^warning:|warning: )' "$log_file" | head -n 20 >&2
      exit 1
    fi

    if (( DO_PUSH == 1 )); then
      git push -f origin "${batch_sha}:refs/heads/verified/p46c2b-${b}"
      echo "[build] Pushed origin/verified/p46c2b-${b} @ ${batch_sha:0:10}!"
    fi
  done
  echo "==================== PHASE 2 COMPLETE =============================="
fi

echo ""
echo "[DONE] All requested P46-C2b-7 GCP tasks completed cleanly!"
