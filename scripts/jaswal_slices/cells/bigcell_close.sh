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
# usage: bigcell_close.sh OWNER [J]     env RUNS, DEP, WORK; DRY=1: only print what would be closed;
#        MAXCLOSE=N: stop after N batches have been started (default: no limit)
#        RECLOSE="n1 n2": run ONLY these PARTIAL batches (SWEEP_QUEUE numbers), also when their missing cells are all in
#        done.tsv already (a close cut short, or one whose restore failed: 12-27 batch 370); other batches wait
# a fetched tar is cached in CT only until it has been copied into the batch checkpoint, then removed
set -u
OWNER=$1; J=${2:-2}
# the corner rule, as in sweep.sh (12-27: a close run without it deferred batch 370's e1_c0, a tier-3 corner cell that
# had passed in the sweep, to the corner list, and the batch stayed PARTIAL)
export CORNERS=${CORNERS:-1}
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
G4=/mnt/project-files/board-1215-sidework/BB7-T2f/g4; RUNS=${RUNS:-$G4/g4b_runsB}
DEP=${DEP:-/tmp/dep/sphere-packing-dimension-4-data}; OUT=${CLOUD_OUT:-$G4/bigcell/cloud-results}
sha() { sha256sum "$1" | cut -c1-64; }
# a cell's tar may have moved out of the project folder (12-26, file-count limit) to jaswal-sp4-data
# claude/project-thread-c1t2gg results/g4b-cloud-cells/<K>.tgz (moved only after its pushed blob matched).
# has_tgz K: the tar is here or in the mirror's tree (no download); get_tgz K: path of a local copy (fetched once).
SP4=${SP4:-/home/user/sp4}; MB=origin/claude/project-thread-c1t2gg; MP=results/g4b-cloud-cells; CT=${CLOUD_TGZ_CACHE:-$WORK/ctgz}
fetched=0; mfetch() { [ $fetched = 1 ] || { git -C "$SP4" fetch -q origin claude/project-thread-c1t2gg 2>/dev/null; fetched=1; }; }
# since 12-27 (50 GiB byte limit) a tar may instead be in a second data repo, in parts under 95 MiB, listed in
# cloud-results/MOVED2.tsv (tab-separated: K, sha256 of the whole tar, bytes, nparts, repo, branch, commit; layout
# cells/<slice>/<K>.tgz.pNN): read through the GitHub REST API (gh api), with no clone (a "blobless" clone through
# this proxy fetched the whole pack, 6.35 GiB): the commit's tree gives each part's blob sha, each part is fetched raw
# and must hash (git hash-object) to that sha, and the joined tar's size and sha256 must equal columns 3 and 2
M2=$OUT/MOVED2.tsv; GH=${MOVED2_GH:-gh}
m2row() { awk -F'\t' -v k="$1" '$1==k{r=$0} END{if(r!="")print r}' "$M2" 2>/dev/null; }
m2get() { local r k h by np rp br cm S i p bs tr; r=$(m2row "$1"); [ -n "$r" ] || return 1
  IFS=$'\t' read -r k h by np rp br cm <<< "$r"; S=${1%%_*}
  tr=$($GH api "repos/$rp/git/trees/$cm?recursive=1" --jq '.tree[]|select(.type=="blob")|"\(.path)\t\(.sha)"' 2>/dev/null) || return 1
  : > "$2.tmp"; for ((i=0; i<np; i++)); do p=cells/$S/$1.tgz.p$(printf %02d $i)
    bs=$(awk -F'\t' -v p="$p" '$1==p{print $2}' <<< "$tr"); [ -n "$bs" ] || { rm -f "$2.tmp"; return 1; }
    $GH api -H 'Accept: application/vnd.github.raw' "repos/$rp/git/blobs/$bs" > "$2.part" 2>/dev/null &&
      [ "$(git hash-object "$2.part")" = "$bs" ] && cat "$2.part" >> "$2.tmp" || { rm -f "$2.tmp" "$2.part"; return 1; }; done; rm -f "$2.part"
  [ "$(sha256sum < "$2.tmp" | cut -c1-64)" = "$h" ] && [ "$(stat -c %s "$2.tmp")" = "$by" ] && mv "$2.tmp" "$2" || { rm -f "$2.tmp"; return 1; }; }
# a MOVED2 row counts only if this machine's gh can see the row's repo (one look per repo per run): closes now run in
# several containers, and only some have that repo
declare -A M2OK
m2ok() { local rp; rp=$(m2row "$1" | cut -f5); [ -n "$rp" ] || return 1
  [ -n "${M2OK[$rp]:-}" ] || { $GH api "repos/$rp" --jq .id > /dev/null 2>&1 && M2OK[$rp]=1 || M2OK[$rp]=0; }; [ "${M2OK[$rp]}" = 1 ]; }
# (12-31, rebuild boxes) with no mirror clone at SP4, the pack folder is read through gh api: its tree once per process
# (745 tars, not truncated), each tar fetched raw by its blob sha and kept only if git hash-object gives that sha
SPR=${SP4_REPO:-ChironTheCentaur/jaswal-sp4-data}; SPTREE=""
sptree() { local s; [ -n "$SPTREE" ] && return 0
  s=$($GH api "repos/$SPR/contents/${MP%/*}?ref=${MB#origin/}" --jq ".[]|select(.name==\"${MP##*/}\")|.sha" 2>/dev/null) && [ -n "$s" ] || return 1
  SPTREE=$($GH api "repos/$SPR/git/trees/$s" --jq '.tree[]|select(.type=="blob")|"\(.path)\t\(.sha)"' 2>/dev/null); [ -n "$SPTREE" ]; }
spblob() { sptree && awk -F'\t' -v p="$1.tgz" '$1==p{print $2}' <<< "$SPTREE"; }
has_tgz() { [ -f "$OUT/$1.tgz" ] && return 0; m2ok "$1" && return 0
  if [ -d "$SP4/.git" ]; then mfetch; git -C "$SP4" cat-file -e "$MB:$MP/$1.tgz" 2>/dev/null; else [ -n "$(spblob "$1")" ]; fi; }
get_tgz() { [ -f "$OUT/$1.tgz" ] && { echo "$OUT/$1.tgz"; return 0; }; mkdir -p "$CT"
  if [ ! -s "$CT/$1.tgz" ] && [ -n "$(m2row "$1")" ]; then m2get "$1" "$CT/$1.tgz" || return 1; fi
  if [ ! -s "$CT/$1.tgz" ] && [ ! -d "$SP4/.git" ]; then local bs; bs=$(spblob "$1"); [ -n "$bs" ] || return 1
    $GH api -H 'Accept: application/vnd.github.raw' "repos/$SPR/git/blobs/$bs" > "$CT/$1.tgz.tmp" 2>/dev/null &&
      [ "$(git hash-object "$CT/$1.tgz.tmp")" = "$bs" ] && mv "$CT/$1.tgz.tmp" "$CT/$1.tgz" || { rm -f "$CT/$1.tgz.tmp"; return 1; }; fi
  if [ ! -s "$CT/$1.tgz" ]; then mfetch; git -C "$SP4" show "$MB:$MP/$1.tgz" > "$CT/$1.tgz.tmp" 2>/dev/null &&
    [ "$(git hash-object "$CT/$1.tgz.tmp")" = "$(git -C "$SP4" rev-parse "$MB:$MP/$1.tgz")" ] && mv "$CT/$1.tgz.tmp" "$CT/$1.tgz" ||
    { rm -f "$CT/$1.tgz.tmp"; return 1; }; fi; echo "$CT/$1.tgz"; }
# GET_ONLY="<K> ...": fetch each cell tar the way a close does (folder, else its MOVED2 repo by gh api with every part's
# git sha and the whole tar's size and sha256 checked, else the jaswal-sp4-data mirror), print the result, exit
if [ -n "${GET_ONLY:-}" ]; then rc=0; for K in $GET_ONLY; do
    if p=$(get_tgz "$K"); then echo "GOT $K sha256=$(sha "$p") bytes=$(stat -c %s "$p") moved2=$(m2row "$K" | cut -f2,5 | tr '\t' ' ') path=$p"
    else echo "FAILED $K (moved2 row: $(m2row "$K" | cut -f5,6 | tr '\t' ' '))"; rc=1; fi; done; exit $rc; fi
nclosed=0
for R in "$RUNS"/S*_T*/; do
  [ -n "${MAXCLOSE:-}" ] && [ "$nclosed" -ge "$MAXCLOSE" ] && { echo "MAXCLOSE=$MAXCLOSE batches started: stopping"; break; }
  R=${R%/}; b=$(basename "$R"); SL=${b%%_*}; PC=${b#*_}
  [ -f "$R/PARTIAL" ] && [ ! -f "$R/DONE" ] && [ -s "$R/cells.list" ] && [ -s "$R/done.tsv" ] || continue
  TY=$(echo "${PC%%_*}" | tr T t); BR=${PC#*_b}; BR=${BR%%_*}; CO=${PC##*_k}
  read -r n REL < <(awk -F'\t' -v s="$SL" -v t="$TY" -v b="$BR" -v c="$CO" '$3==s && $4==t && $5==b && $6==c {print $1, $2}' "$RUNS/SWEEP_QUEUE.tsv")
  [ -n "${n:-}" ] || { echo "$b: not in SWEEP_QUEUE"; continue; }
  [ -n "${RECLOSE:-}" ] && case " $RECLOSE " in *" $n "*) ;; *) continue;; esac
  # a batch whose close failed (claims/<n>.failed) is not retried every pass: only when RECLOSE names it
  [ -f "$RUNS/claims/$n.failed" ] && case " ${RECLOSE:-} " in *" $n "*) ;; *) echo "$b: close failed before (claims/$n.failed): RECLOSE=$n to retry"; continue;; esac
  m=$(awk 'NR==FNR{if($1 !~ /^#/) d[$1]=1; next} !($1 in d){print $1}' "$R/done.tsv" "$R/cells.list")
  [ -n "$m" ] || case " ${RECLOSE:-} " in *" $n "*) ;; *) continue;; esac
  # readiness first, before any claim (12-28, ord4): the claim's settle wait on every not-ready PARTIAL made one scan
  # of ~100 batches cost over an hour with nothing built
  # a built cell whose tar this box cannot reach is said (12-28, xusx: data repos not attached, batches skipped silently)
  rdy=1; for c in $m; do [ -f "$OUT/${SL}_${PC}_$c.done" ] || { rdy=0; break; }
    has_tgz "${SL}_${PC}_$c" || { rdy=0; echo "$b: $c is built but its tar is not reachable here (folder, MOVED2 repo access, sp4 pack)"; break; }; done
  [ $rdy = 1 ] || continue
  # local disk before the claim (12-28, 1dcTAX: disk full while restoring batch 366): CLOSE_DISK_MIN bytes (8 GB) plus
  # three times the batch's checkpoint tars (copied, unpacked, then built over) must be free where the tree is
  # (12-28) plus the missing cells' tars, not yet in the checkpoint: folder size, else MOVED2's bytes column (a pack tar,
  # a few MB, counts 0)
  if [ "${DRY:-0}" != 1 ]; then ck=$(du -cb "$R"/ckpt/*.tgz 2>/dev/null | tail -1 | cut -f1); fr=$(df -B1 --output=avail "$ROOT" | tail -1)
    for c in $m; do K=${SL}_${PC}_$c; z=$(stat -c %s "$OUT/$K.tgz" 2>/dev/null || awk -F'\t' -v k="$K" '$1==k{print $3; exit}' "$M2" 2>/dev/null)
      [[ ${z:-0} =~ ^[0-9]+$ ]] && ck=$(( ${ck:-0} + ${z:-0} )); done
    [ "$fr" -ge $(( ${CLOSE_DISK_MIN:-8000000000} + 3 * ${ck:-0} )) ] || { echo "$b: not closed here: $fr bytes free on local disk, needs $(( ${CLOSE_DISK_MIN:-8000000000} + 3 * ${ck:-0} ))"; continue; }; fi
  # swap before the claim (12-28, ladder-cloud batch 362): a close can rebuild a cloud-built cell's parts, and a cell on
  # CLOUD3/CLOUD4 needs BIGSWAP_GIB (12) GiB of swap to build, as on the cloud runners; CLOSE_NOSWAP=1 skips the check
  if [ "${DRY:-0}" != 1 ] && [ "${CLOSE_NOSWAP:-0}" != 1 ]; then sw=$(awk '/^SwapTotal/{print int($2/1048576)}' /proc/meminfo)
    if [ "${sw:-0}" -lt "${BIGSWAP_GIB:-12}" ] && cat "$G4/bigcell/CLOUD3.tsv" "$G4/bigcell/CLOUD4.tsv" 2>/dev/null |
         awk -F'\t' -v s="$SL" -v p="$PC" '$1==s && $2==p {f=1} END {exit !f}'; then
      echo "$b: not closed here: ${sw:-0} GiB swap, needs ${BIGSWAP_GIB:-12} (cells on CLOUD3/CLOUD4)"; continue; fi; fi
  # close claim (12-27, closes in several containers): RUNS/claims/<n>.close.d/owner holds a token, read back after
  # CLAIM_SETTLE s (the mount's mkdir is not atomic); a claim of this OWNER is resumed, one untouched for CLOSE_STALE s
  # (4 h) is taken over; it is removed when this run leaves the batch, whatever the outcome
  cc=; if [ "${DRY:-0}" != 1 ]; then cc=$RUNS/claims/$n.close.d; tok="$OWNER $(hostname) $$ $RANDOM"
    if mkdir "$cc" 2>/dev/null || { [ "$(cut -d' ' -f1 "$cc/owner" 2>/dev/null)" != "$OWNER" ] &&
         [ $(( $(date +%s) - $(stat -c %Y "$cc/owner" 2>/dev/null || echo 0) )) -gt "${CLOSE_STALE:-14400}" ]; }; then
      echo "$tok" > "$cc/owner" && sleep "${CLAIM_SETTLE:-45}"
      [ "$(cat "$cc/owner" 2>/dev/null)" = "$tok" ] || { echo "$b: close claim lost to $(cat "$cc/owner" 2>/dev/null)"; continue; }
    elif [ "$(cut -d' ' -f1 "$cc/owner" 2>/dev/null)" = "$OWNER" ]; then echo "$tok" > "$cc/owner"
    else continue; fi; fi
  relc() { [ -n "$cc" ] && rm -rf -- "${cc:?}"; }
  ok=1; T=$(mktemp -d); : > "$T/add"
  for c in $m; do K=${SL}_${PC}_$c; d=$OUT/$K.done
    [ -f "$d" ] && has_tgz "$K" || { ok=0; break; }
    h=$(awk '{print $2}' "$d"); f=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL/Cells/${PC}_$c.lean
    # DRY (every maintenance tick) only looks; the tar is read, and fetched if it moved, when the batch is closed
    if [ "${DRY:-0}" != 1 ]; then tg=$(get_tgz "$K") || { echo "$b: $c tar not readable here or in the mirror"; ok=0; break; }
      [ "$(tar xzOf "$tg" "$f" 2>/dev/null | sha256sum | cut -c1-64)" = "$h" ] || { echo "$b: $c tar does not hold its .done module"; ok=0; break; }; fi
    echo "$c $h" >> "$T/add"; done
  if [ $ok = 0 ]; then rm -rf "$T"; [ "${DRY:-0}" = 1 ] || { for c in $m; do rm -f "$CT/${SL}_${PC}_$c.tgz"; done; }; relc; continue; fi
  echo "$b (batch $n): $(echo "$m" | wc -w) missing cells, all built elsewhere: $(echo $m)"
  [ "${DRY:-0}" = 1 ] && { rm -rf "$T"; continue; }
  c=$RUNS/claims/$n.d; mkdir -p "$c"; o=$(cat "$c/owner" 2>/dev/null)
  [ "$o" = "$OWNER" ] || { echo "$o" > "$c/prev_owner"; echo "$OWNER" > "$c/owner"; }
  K=$R/ckpt; mkdir -p "$K"; touch "$K/.written_by_ckpt_cells" "$K/index.tsv"
  while read -r cid h; do
    # a cell already in the checkpoint at this sha still needs its done.tsv line (12-28, batch 366: an earlier close put
    # e183_c2's tar in the checkpoint, a DEFER then dropped its done.tsv line, and this skip left it out, so it was DEFERred again)
    if grep -qP "^\Q$cid\E\t\Q$h\E\t" "$K/index.tsv"; then grep -q "^$cid " "$R/done.tsv" || echo "$cid $h" >> "$R/done.tsv"; continue; fi
    # one past the largest tar number in use (local, index, MOVED.tsv): the count of local tars reused a moved tar's name
    i=$( { ls "$K"; cut -f3 "$K/index.tsv"; cut -f1 "$K/MOVED.tsv" 2>/dev/null; } | grep -oP '^m?\K[0-9]{4}(?=\.tgz$)' | sort -n | tail -1)
    t=$K/$(printf '%04d' $(( 10#${i:-0} + 1 ))).tgz
    tg=$(get_tgz "${SL}_${PC}_$cid") && cp "$tg" "$t.tmp" && cmp -s "$tg" "$t.tmp" && mv "$t.tmp" "$t" &&
      printf '%s\t%s\t%s\n' "$cid" "$h" "$(basename "$t")" >> "$K/index.tsv" || { echo "$b: could not add $cid to the checkpoint"; ok=0; break; }
    case $tg in "$CT"/*) rm -f "$tg" ;; esac
    grep -q "^$cid " "$R/done.tsv" || echo "$cid $h" >> "$R/done.tsv"; done < "$T/add"
  rm -rf "$T"; [ $ok = 1 ] || { relc; continue; }
  nclosed=$((nclosed + 1))
  # PARTIAL stays until the batch is DONE (12-28, batch 247: a close stopped mid-run left neither PARTIAL nor DONE, and
  # nothing would take it again); a run that ends neither DONE nor PARTIAL keeps it too, with claims/<n>.failed
  echo "[$(date -u +%FT%TZ)] batch $n $SL $PC close start"
  scripts/jaswal_slices/cells/prep_slice.sh "$DEP" "$REL" "$SL" || { echo "batch $n PREP FAILED"; relc; continue; }
  fg=$(awk -F'\t' -v n="$n" '$1==n{print $8}' "$RUNS/SWEEP_QUEUE.tsv")
  # cell checkpoints while the close builds (12-28, batch 365: 1 of 87 cells in its checkpoint, a 96-min rebuild, and a
  # closer runs no ckpt_loop): every CKPT_EVERY s (1200) ckpt_cells.sh save for this batch, stopped (between saves, so no
  # save is cut) once run_piece3 returns; a restart then resumes the close from the saved cells (resume_close.sh N)
  # the same loop keeps the close claim fresh (12-28): a close running past CLOSE_STALE (4 h, e.g. a gate rebuilding big
  # parts) was takeable by another box while still alive; now only a claim untouched for 4 h, a dead close, is taken over
  sf=$(mktemp -u); ( e=0; while [ ! -e "$sf" ]; do sleep 5; e=$((e + 5))
      [ $((e % 300)) = 0 ] && [ -n "$cc" ] && [ -f "$cc/owner" ] && touch "$cc/owner"
      [ $e -ge "${CKPT_EVERY:-1200}" ] && [ ! -e "$sf" ] && [ ! -f "$R/DONE" ] && { e=0
        bash scripts/jaswal_slices/cells/ckpt_cells.sh save "$R" "$ROOT" "$SL" "$PC" >> "$WORK/close_ckpt.log" 2>&1 ||
          echo "$(date -u +%FT%TZ) ERROR: close checkpoint of $b failed or was skipped" | tee -a "$WORK/CKPT_ERRORS" >> "$WORK/close_ckpt.log"; }
    done ) & sv=$!
  GATE_FULL=${fg:-0} scripts/jaswal_slices/cells/run_piece3.sh "$DEP" "$REL" "$SL" "$TY" "$BR" "$CO" "$J" "$RUNS"; prc=$?
  touch "$sf"; wait "$sv"; rm -f "$sf"
  [ -f "$R/DONE" ] && [ -d "$R/ckpt" ] && bash scripts/jaswal_slices/cells/ckpt_cells.sh drop "$R" "$ROOT" "$SL" "$PC"
  # a close that did not end DONE (PARTIAL, failed) leaves the batch's cells in this tree (DONE removes them, run_piece3):
  # one last checkpoint save, and only if it succeeds the cell files go (12-28, g73y8fc: 7.6 GB left in the tree)
  if [ ! -f "$R/DONE" ]; then DPc=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL/Cells
    if bash scripts/jaswal_slices/cells/ckpt_cells.sh save "$R" "$ROOT" "$SL" "$PC" >> "$WORK/close_ckpt.log" 2>&1; then
      rm -f "$DPc"/${PC}_e*.lean .lake/build/lib/lean/$DPc/${PC}_e*.* .lake/build/ir/$DPc/${PC}_e*.* 2>/dev/null
      echo "$b: cells saved to the checkpoint and removed from this tree"
    else echo "$b: last checkpoint save failed or skipped: cell files kept in this tree"; fi; fi
  [ $prc = 5 ] && date -u +%FT%TZ > "$RUNS/claims/$n.partial"
  [ $prc = 0 ] || [ $prc = 5 ] || { date -u +%FT%TZ > "$RUNS/claims/$n.failed"; [ -f "$R/DONE" ] || touch "$R/PARTIAL"; }
  # a close that DEFERs the very cells it brought in (12-28, ladder batch 323: 5 restored cloud cells DEFERred, the batch
  # still "closable", and the loop closed it again 90 s later, ~50 min a pass) counts as failed: RECLOSE retries it
  if [ $prc = 5 ] && [ ! -f "$R/DONE" ]; then dfr=; for c in $m; do grep -q "^$c DEFER " "$R/cells.out" 2>/dev/null && dfr="$dfr $c"; done
    [ -n "$dfr" ] && { echo "$(date -u +%FT%TZ) restored cells DEFERred:$dfr" > "$RUNS/claims/$n.failed"; echo "$b: restored cells DEFERred:$dfr (claims/$n.failed)"; }; fi
  [ -f "$R/DONE" ] && rm -f "$R/PARTIAL" "$RUNS/claims/$n.partial"
  echo "[$(date -u +%FT%TZ)] batch $n close end rc=$prc"; relc
done
