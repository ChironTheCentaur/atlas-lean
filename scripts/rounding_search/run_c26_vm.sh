#!/bin/bash
# cover26 in MathlibExt on a big VM: stage, build all 692 modules (c26_drive.py), then the gate.
# Restartable: rerun this same script after any preemption. Finished modules are skipped (ledger + .olean);
# every 30 min (and at the end) the C26 build outputs, ledger and logs are copied to BKT; on a fresh disk
# with no ledger they are restored from BKT first (lake replays them if the bytes and deps are the same).
# Env: COMMIT (required: the commit this run is for), JOBS (default 28), MINFREE (GB, default 18),
#      BKT (default gs://rhlabwork-atlas-vm-1209/c26lib-2026-12-31), WORK (ledger/logs dir, default ~/c26lib).
set -u
: "${COMMIT:?set COMMIT to the commit you checked out}"
JOBS=${JOBS:-28}; MINFREE=${MINFREE:-18}; BKT=${BKT:-gs://rhlabwork-atlas-vm-1209/c26lib-2026-12-31}
WORK=${WORK:-$HOME/c26lib}; mkdir -p "$WORK"
REL=MathlibExt/Geometry/SpherePackingDimensionFour/RoundingSearch/C26
export PATH=$HOME/.elan/bin:$PATH
[ "$(git rev-parse HEAD)" = "$COMMIT" ] || { echo "HEAD is not $COMMIT"; exit 2; }
lake exe cache get || exit 3
bash scripts/rounding_search/stage_c26_lib.sh || exit 4
OUTS=".lake/build/lib/lean/$REL .lake/build/ir/$REL"
if [ ! -s "$WORK/ledger.jsonl" ] && gsutil -q stat "$BKT/ledger.jsonl" 2>/dev/null; then
  echo "restoring from $BKT"; for d in $OUTS; do mkdir -p "$d"; gsutil -q -m rsync -r "$BKT/$d" "$d"; done
  gsutil -q cp "$BKT/ledger.jsonl" "$WORK/ledger.jsonl"
fi
save() { for d in $OUTS; do [ -d "$d" ] && gsutil -q -m rsync -r "$d" "$BKT/$d"; done
         gsutil -q cp "$WORK/ledger.jsonl" "$BKT/ledger.jsonl"; gsutil -q -m rsync -r "$WORK/logs" "$BKT/logs"; }
( while sleep 1800; do save; done ) & SAVER=$!; trap 'kill $SAVER 2>/dev/null' EXIT
lake build MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastData \
  MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.Defs || exit 5
python3 -I scripts/rounding_search/c26_drive.py . "$WORK/ledger.jsonl" --max-jobs "$JOBS" --min-free-gb "$MINFREE" \
  2>&1 | tee -a "$WORK/drive.out"; rc=${PIPESTATUS[0]}; save
[ $rc -eq 0 ] || { echo "driver rc=$rc (see $WORK/logs/<module>.log)"; exit 10; }
C26_LIB=1 STEPS=138 python3 -I scripts/rounding_search/gate_c26.py 2>&1 | tee "$WORK/gate.out"
gsutil -q cp "$WORK/gate.out" "$WORK/drive.out" "$BKT/"
grep -q '^VERDICT PART 138 PASS' "$WORK/gate.out" && { echo C26LIB DONE; touch "$WORK/C26LIB.DONE"; exit 0; }
echo "gate did not PASS"; exit 11
