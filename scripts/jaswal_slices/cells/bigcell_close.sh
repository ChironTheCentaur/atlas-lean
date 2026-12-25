#!/usr/bin/env bash
# Close PARTIAL batches whose missing cells have all been built elsewhere (g4/bigcell/cloud-results/<K>.done + .tgz,
# from bigcell_cloud.sh). For each such batch R (RUNS/<slice>_<piece>, PARTIAL, not DONE):
#   1. every missing cell (cells.list less done.tsv) has a .done whose top-module sha is read back from its .tgz;
#      otherwise the batch is left as it is (it still waits for the cloud list or the PC)
#   2. the claim moves to OWNER (claims/<n>.d/owner; the former owner is kept in claims/<n>.d/prev_owner), so the
#      former owner's sweep does not run the batch at the same time
#   3. each cell's tar becomes a new checkpoint tar of the batch (R/ckpt/<n>.tgz + index lines, the format of
#      ckpt_cells.sh) and its line goes into done.tsv; then R/PARTIAL and claims/<n>.partial go
#   4. run_piece3.sh resumes the batch here: the dump again, every saved cell restored from the checkpoint (a cell
#      not in it is rebuilt), the piece module, the gate, DONE
# usage: bigcell_close.sh OWNER [J]     env RUNS, DEP, WORK; DRY=1: only print what would be closed
set -u
OWNER=$1; J=${2:-2}
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
G4=/mnt/project-files/board-1215-sidework/BB7-T2f/g4; RUNS=${RUNS:-$G4/g4b_runsB}
DEP=${DEP:-/tmp/dep/sphere-packing-dimension-4-data}; OUT=${CLOUD_OUT:-$G4/bigcell/cloud-results}
sha() { sha256sum "$1" | cut -c1-64; }
for R in "$RUNS"/S*_T*/; do R=${R%/}; b=$(basename "$R"); SL=${b%%_*}; PC=${b#*_}
  [ -f "$R/PARTIAL" ] && [ ! -f "$R/DONE" ] && [ -s "$R/cells.list" ] && [ -s "$R/done.tsv" ] || continue
  TY=$(echo "${PC%%_*}" | tr T t); BR=${PC#*_b}; BR=${BR%%_*}; CO=${PC##*_k}
  read -r n REL < <(awk -F'\t' -v s="$SL" -v t="$TY" -v b="$BR" -v c="$CO" '$3==s && $4==t && $5==b && $6==c {print $1, $2}' "$RUNS/SWEEP_QUEUE.tsv")
  [ -n "${n:-}" ] || { echo "$b: not in SWEEP_QUEUE"; continue; }
  m=$(awk 'NR==FNR{if($1 !~ /^#/) d[$1]=1; next} !($1 in d){print $1}' "$R/done.tsv" "$R/cells.list")
  [ -n "$m" ] || continue
  ok=1; T=$(mktemp -d)
  for c in $m; do K=${SL}_${PC}_$c; d=$OUT/$K.done
    [ -f "$d" ] && [ -f "$OUT/$K.tgz" ] || { ok=0; break; }
    h=$(awk '{print $2}' "$d"); f=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL/Cells/${PC}_$c.lean
    [ "$(tar xzOf "$OUT/$K.tgz" "$f" 2>/dev/null | sha256sum | cut -c1-64)" = "$h" ] || { echo "$b: $c tar does not hold its .done module"; ok=0; break; }
    echo "$c $h" >> "$T/add"; done
  if [ $ok = 0 ]; then rm -rf "$T"; continue; fi
  echo "$b (batch $n): $(echo "$m" | wc -w) missing cells, all built elsewhere: $(echo $m)"
  [ "${DRY:-0}" = 1 ] && { rm -rf "$T"; continue; }
  c=$RUNS/claims/$n.d; mkdir -p "$c"; o=$(cat "$c/owner" 2>/dev/null)
  [ "$o" = "$OWNER" ] || { echo "$o" > "$c/prev_owner"; echo "$OWNER" > "$c/owner"; }
  K=$R/ckpt; mkdir -p "$K"; touch "$K/.written_by_ckpt_cells" "$K/index.tsv"
  while read -r cid h; do grep -q "^$cid	" "$K/index.tsv" && continue
    i=$(ls "$K"/[0-9][0-9][0-9][0-9].tgz 2>/dev/null | wc -l); t=$K/$(printf '%04d' $((i + 1))).tgz
    cp "$OUT/${SL}_${PC}_$cid.tgz" "$t.tmp" && cmp -s "$OUT/${SL}_${PC}_$cid.tgz" "$t.tmp" && mv "$t.tmp" "$t" &&
      printf '%s\t%s\t%s\n' "$cid" "$h" "$(basename "$t")" >> "$K/index.tsv" || { echo "$b: could not add $cid to the checkpoint"; ok=0; break; }
    grep -q "^$cid " "$R/done.tsv" || echo "$cid $h" >> "$R/done.tsv"; done < "$T/add"
  rm -rf "$T"; [ $ok = 1 ] || continue
  rm -f "$R/PARTIAL" "$RUNS/claims/$n.partial"
  echo "[$(date -u +%FT%TZ)] batch $n $SL $PC close start"
  scripts/jaswal_slices/cells/prep_slice.sh "$DEP" "$REL" "$SL" || { echo "batch $n PREP FAILED"; continue; }
  fg=$(awk -F'\t' -v n="$n" '$1==n{print $8}' "$RUNS/SWEEP_QUEUE.tsv")
  GATE_FULL=${fg:-0} scripts/jaswal_slices/cells/run_piece3.sh "$DEP" "$REL" "$SL" "$TY" "$BR" "$CO" "$J" "$RUNS"; prc=$?
  [ $prc = 5 ] && date -u +%FT%TZ > "$RUNS/claims/$n.partial"
  [ $prc = 0 ] || [ $prc = 5 ] || date -u +%FT%TZ > "$RUNS/claims/$n.failed"
  echo "[$(date -u +%FT%TZ)] batch $n close end rc=$prc"
done
