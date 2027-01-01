#!/usr/bin/env bash
# Big cells that fit a 15 GB container once split by check (g4/bigcell/CLOUD.tsv, written by bigcell_data.sh: largest
# piece net at most SPLIT_MAXF fields), built here instead of on the PC. For each row not yet done or claimed:
#   claim  g4/bigcell/cloud-results/claims/<slice>_<piece>_<cell>.d (atomic mkdir, holding OWNER)
#   slice  RUNS/slices/<S>/{Tab,CellTab}.lean put in the tree (byte-identical if present), then prep_slice.sh builds them
#   table  gen_cells.py from the deposit, as run_piece2.sh (byte-identical to the tree's if present), built
#   cell   the sweep's own build_cells.sh on the cell's dump extract (project folder, else the jaswal-sp4-data mirror
#          results/g4b-bigcell-dumps/), SPLIT_EST=0 so the cell is split by check and built part by part under the
#          memory gate (build_cells.sh splitbuild)
#   tar    cloud-results/<K>.tgz: the built top module and parts (sources + build files), read back
#   result cloud-results/<K>.done = "<cell> <sha256 of the top module> unsplit=<sha256 of the generated module> engine=…"
#          when the PASS line's unsplit sha equals the pack's CELLS.tsv row (if the cell was packed) and the .ok equals
#          the top module on disk; else <K>.fail with the reason. The cell's logs stay in cloud-results/<K>/.
# Restart-proof: one cell is one claim (10-25 min); a claim whose owner left no .done/.fail is retaken by the same OWNER.
# The PARTIAL batches close when these results (and the PC's) are ingested into their done.tsv.
# A cell whose dump extract is neither in the project folder nor in a jaswal-sp4-data clone (SP4, DUMP_MIRROR) is left
# unclaimed for a container that has one. PACK_CELLS: CELLS.tsv of pack 84f2f71 (the last that held all 107 packed ones).
# usage: bigcell_cloud.sh OWNER [MAX_CELLS]      env RUNS, DEP, PACK_CELLS, SP4, DUMP_MIRROR
set -u
OWNER=$1; MAX=${2:-100000}
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
G4=/mnt/project-files/board-1215-sidework/BB7-T2f/g4; RUNS=${RUNS:-$G4/g4b_runsB}
DEP=${DEP:-/tmp/dep/sphere-packing-dimension-4-data}; CL=${CLOUD_LIST:-$G4/bigcell/CLOUD.tsv}; BL=${BIGCELL_LIST:-$G4/bigcell/BIGCELL.tsv}
OUT=${CLOUD_OUT:-$G4/bigcell/cloud-results}; mkdir -p "$OUT/claims"
EH=$(git rev-parse HEAD)
# preflight: a runner without lake or flint fails every cell in seconds (12-25 21:36Z, one helper: 117 .fail files)
command -v lake > /dev/null || { echo "PREFLIGHT FAILED: no lake on PATH"; exit 6; }
python3 -c "import flint" 2>/dev/null || { echo "PREFLIGHT FAILED: python3 cannot import flint"; exit 6; }
[ -d "$DEP/certificates" ] || { echo "PREFLIGHT FAILED: no deposit at DEP=$DEP"; exit 6; }
# swap: every cell here has a part near 12.2 GB private memory against the 14.3 GB cap; without swap that part was
# killed twice in one helper's container (S2355 e209_c0, 21:47Z). CLOUD_NOSWAP=1 runs without.
sw=$(awk '/^SwapTotal/{print int($2/1048576)}' /proc/meminfo)
[ "${sw:-0}" -ge 4 ] || [ "${CLOUD_NOSWAP:-0}" = 1 ] || { echo "PREFLIGHT FAILED: ${sw:-0} GiB swap, need 4 (see g4/DEG16_PLAN.md, Cloud big cells, step 0)"; exit 6; }
n=0; nf=0
# CLOUD2.tsv (12-26): cells whose largest piece net is over 12,000 fields (up to 17,576), measured to fit once split
CL2=${CLOUD_LIST2:-$G4/bigcell/CLOUD2.tsv}; [ -n "${CLOUD_LIST:-}" ] && [ -z "${CLOUD_LIST2:-}" ] && CL2=/dev/null
# CLOUD3.tsv (12-26 23:20Z): largest piece net over 17,576 and at most CLOUD3_MAXF fields (bigcell_data.sh), read only
# with at least BIGSWAP_GIB swap; their parts are built with that limit in place of CLOUD_MAXF
CL3=${CLOUD_LIST3:-$G4/bigcell/CLOUD3.tsv}; [ -n "${CLOUD_LIST:-}" ] && [ -z "${CLOUD_LIST3:-}" ] && CL3=/dev/null
[ "$sw" -ge "${BIGSWAP_GIB:-12}" ] || CL3=/dev/null
# CLOUD4.tsv (12-27): cells whose largest piece needs chunking (bigcell_data.sh), read first; every runner on this kit
# chunks each piece over CHUNK_MAXF fields (build_cells.sh), so pieces up to CLOUD4_MAXF fields build
CL4=${CLOUD_LIST4:-$G4/bigcell/CLOUD4.tsv}; [ -n "${CLOUD_LIST:-}" ] && [ -z "${CLOUD_LIST4:-}" ] && CL4=/dev/null
# a piece in the plain bindFExScaled form is not chunked (build_cells.sh) and builds whole: S2300 T000_b0_k100 e183_c0
# (27,000 fields) peaked at 13.6 GB RSS with 8 GB of swap in use (ordlx-cloud, 12-27), so CLOUD4 needs BIGSWAP_GIB swap too
[ "$sw" -ge "${BIGSWAP_GIB:-12}" ] || CL4=/dev/null
export CHUNK_MAXF=${CHUNK_MAXF:-10000}
# small swap (12-26, helper 4 with 6 GB: 17 of 41 cells killed, each after ~10 min, all max_piece_fields 11700): under
# BIGSWAP_GIB of swap, skip rows whose largest piece size is one that has been killed for memory (an oom=split .fail)
# in any container; they are left to containers with 14 GB swap. Sizes come from the .fail files, never typed here.
# <K>.fail-lowswap: a kill in a container under BIGSWAP_GIB, renamed so 14 GB runners retry the cell; it still counts here.
KILLED=" "; [ "$sw" -lt "${BIGSWAP_GIB:-12}" ] && KILLED=" $(grep -ho 'oom=split.*maxf=[0-9]*' "$OUT"/*.fail "$OUT"/*.fail-lowswap 2>/dev/null | grep -o '[0-9]*$' | sort -u | tr '\n' ' ')"
[ "$KILLED" = " " ] || echo "[$(date -u +%FT%TZ)] $OWNER: ${sw} GiB swap < ${BIGSWAP_GIB:-12}: skipping rows with largest piece of${KILLED}fields"
# kit check (12-27): runners on kits from before chunking kept taking cells with pieces over 10,000 fields and deferring
# them to the PC (S2440 T001_b1_k001 e183_c1, 4 times). Before each claim the runner reads the KIT_COMMIT line of
# DEG16_PLAN.md; when this checkout's HEAD is not that commit it fetches the branch (origin, then KIT_URL, the
# repository's full URL: some runners' origin cannot serve the branch, 12-27 wyrmun), checks the commit out (detached)
# and starts this script again from it (exit code 11 of the loop -> exec), with nothing claimed. If the fetch or the
# checkout fails it keeps building on its own kit and says so loudly before every claim (a stopped runner costs more
# than one a kit behind). An unreadable or empty line changes nothing (the mount can glitch). KIT_CHECK=0 turns the
# check off; KIT_SWITCH=0 only logs. The exec is on the same line as the call: bash has read the whole line before
# the checkout rewrites this file.
PLAN=${KIT_PLAN:-$G4/DEG16_PLAN.md}; SELF=$ROOT/scripts/jaswal_slices/cells/bigcell_cloud.sh
KIT_URL=${KIT_URL:-https://github.com/ChironTheCentaur/atlas-lean.git}; KB=${KIT_BRANCH:-claude/project-thread-c1t2gg}
# 12-28 (1LTib): each kit fetch through the proxy left a further ~1.9 GB pack of the same objects, and the small boxes
# filled one after another. After a switch, two or more packs over 500 MB are merged into one (git repack -a -d), only
# when the disk has room for one more copy of the largest; otherwise a WARNING
pack_tidy() { local big n fr; n=$(find .git/objects/pack -name '*.pack' -size +${PACK_BIG:-500M} 2>/dev/null | wc -l); [ "$n" -ge 2 ] || return 0
  big=$(find .git/objects/pack -name '*.pack' -printf '%s\n' 2>/dev/null | sort -n | tail -1); fr=$(df -B1 --output=avail . | tail -1)
  if [ "$fr" -gt $(( big + ${PACK_ROOM:-1073741824} )) ]; then git repack -a -d -q && echo "[$(date -u +%FT%TZ)] $OWNER: merged $n large packs ($(du -sh .git/objects/pack | cut -f1) now)"
  else echo "[$(date -u +%FT%TZ)] $OWNER: WARNING: $n large packs in .git and no room to merge them ($fr bytes free)"; fi; }
kit_ok() { local k; [ "${KIT_CHECK:-1}" = 0 ] && return 0; k=$(grep -m1 -oP '^KIT_COMMIT: *\K[0-9a-f]{7,40}' "$PLAN" 2>/dev/null)
  [ -z "$k" ] && return 0; case $EH in "$k"*) return 0;; esac
  echo "[$(date -u +%FT%TZ)] $OWNER: KIT_COMMIT is $k, this runner is on ${EH:0:11}"
  if [ "${KIT_SWITCH:-1}" != 0 ]; then
    { git cat-file -e "$k^{commit}" 2>/dev/null || git fetch -q origin "$KB" 2>/dev/null; git cat-file -e "$k^{commit}" 2>/dev/null ||
      git fetch -q "$KIT_URL" "$KB" 2>/dev/null; git cat-file -e "$k^{commit}" 2>/dev/null; } &&
      git checkout -q --detach "$k" 2>/dev/null && case $(git rev-parse HEAD) in "$k"*) true;; *) false;; esac &&
      { echo "[$(date -u +%FT%TZ)] $OWNER: switched to $k, restarting"; pack_tidy; return 2; }
    echo "[$(date -u +%FT%TZ)] $OWNER: WARNING: could not fetch or check out $k (from origin or $KIT_URL); still building on ${EH:0:11}: please restart this runner on KIT_COMMIT"; fi
  return 0; }
kit_ok; kr=$?; [ $kr = 2 ] && exec bash "$SELF" "$@"; [ $kr = 1 ] && exit 10
# folder space (12-27: the project folder hit its 50 GiB quota 16:50-17:31Z and runners failed cells on it). df on the
# mount says 1 PB, so a watcher (helper 4) writes g4/bigcell/FOLDER_FREE = "<free bytes> <UTC time>" every 30 min.
# Before each claim: free under FREE_MIN bytes (4 GiB) in a reading under FREE_MAXAGE s (2 h) old, or a probe file that
# cannot be written in the claims folder, pauses the runner (log "PAUSED", sleep FREE_SLEEP s, look again; it never
# exits for this). A missing or stale reading is logged and does not pause: a stopped watcher must not stop every runner.
FF=${FOLDER_FREE:-$G4/bigcell/FOLDER_FREE}
folder_wait() { local b t a pr; while :; do pr=$OUT/claims/.probe.$OWNER.$$
    if ! { echo probe > "$pr" && [ -s "$pr" ]; }; then rm -f "$pr" 2>/dev/null
      echo "[$(date -u +%FT%TZ)] $OWNER: PAUSED: project folder refuses writes"; sleep "${FREE_SLEEP:-600}"; continue; fi; rm -f "$pr"
    read -r b t 2>/dev/null < "$FF" || { echo "[$(date -u +%FT%TZ)] $OWNER: no folder reading at $FF (not pausing)"; return 0; }
    a=$(( $(date -u +%s) - $(date -u -d "$t" +%s 2>/dev/null || echo 0) ))
    [ "$a" -gt "${FREE_MAXAGE:-7200}" ] && { echo "[$(date -u +%FT%TZ)] $OWNER: folder reading is ${a} s old (not pausing)"; return 0; }
    case $b in ''|*[!0-9-]*) echo "[$(date -u +%FT%TZ)] $OWNER: folder reading unreadable: $b (not pausing)"; return 0;; esac
    # 12-28: the pause line can be raised without a kit change: bigcell/FREE_MIN = "<bytes> [<bytes for odd owners>]"
    # (owner parity = cksum of OWNER), so half the runners can pause first; FREE_MIN env, else 4 GiB, when absent
    fm=${FREE_MIN:-4294967296}; if read -r fa fo < "$(dirname "$FF")/FREE_MIN" 2>/dev/null && [[ $fa =~ ^[0-9]+$ ]]; then fm=$fa
      [ $(( $(printf '%s' "$OWNER" | cksum | cut -d' ' -f1) % 2 )) = 1 ] && [[ ${fo:-} =~ ^[0-9]+$ ]] && fm=$fo; fi
    [ "$b" -ge "$fm" ] && return 0
    echo "[$(date -u +%FT%TZ)] $OWNER: PAUSED: project folder low ($b bytes free at $t, pause line $fm)"; sleep "${FREE_SLEEP:-600}"; done; }
awk -F'\t' 'FNR>1{print $1, $2, $3, $4}' "$CL4" "$CL" "$CL2" "$CL3" 2>/dev/null | while read -r SL PC C MF; do
  [ "$n" -ge "$MAX" ] && break
  kit_ok; kr=$?; [ $kr = 2 ] && exit 11; [ $kr = 1 ] && exit 10
  folder_wait
  K=${SL}_${PC}_$C; [ -f "$OUT/$K.done" ] || [ -f "$OUT/$K.fail" ] && continue
  case "$KILLED" in *" $MF "*) continue;; esac
  # the project folder is a network mount where mkdir is not atomic between containers (12-26 07:29Z: ord3 and another
  # runner both took S2420 T001_b0_k010 e209_c1): the claim holds a token, read back after CLAIM_SETTLE s; the last
  # writer keeps it, the other runner moves on. A runner resumes a claim of its own OWNER after a restart.
  tok="$OWNER $(hostname) $$ $RANDOM"
  # a full project folder (12-27 16:53-17:31Z) still takes mkdir but refuses the owner file: that left empty claim
  # folders that blocked the cell for every runner, so a failed owner write removes the claim and stops the runner
  if mkdir "$OUT/claims/$K.d" 2>/dev/null; then
    if ! echo "$tok" > "$OUT/claims/$K.d/owner" || [ ! -s "$OUT/claims/$K.d/owner" ]; then
      rm -f "$OUT/claims/$K.d/owner"; rmdir "$OUT/claims/$K.d" 2>/dev/null
      echo "[$(date -u +%FT%TZ)] $K: owner file of the claim could not be written: STOPPED (project folder full?)"; exit 9; fi
    sleep "${CLAIM_SETTLE:-45}"
    [ "$(cat "$OUT/claims/$K.d/owner" 2>/dev/null)" = "$tok" ] || { echo "[$(date -u +%FT%TZ)] $K: claim lost to $(cat "$OUT/claims/$K.d/owner" 2>/dev/null)"; continue; }
  elif [ "$(cut -d' ' -f1 "$OUT/claims/$K.d/owner" 2>/dev/null)" != "$OWNER" ]; then continue; fi
  [ -f "$OUT/$K.done" ] && continue
  n=$((n+1)); L=$OUT/$K/$OWNER; mkdir -p "$L"; echo "[$(date -u +%FT%TZ)] $OWNER cell $K start"
  # FAILSTOP (3) failures in a row stop the runner: more likely the setup than the cells
  # a part killed for memory is the cell's own size, not the setup: it does not count, and the next pack sends the
  # cell to the PC (bigcell_data.sh)
  # a failure while the project folder refuses writes is the folder's, not the cell's ("flock: write error", 12-27
  # 16:53Z): no .fail then; the claim stays with this OWNER, which retakes the cell after a restart
  fail() { [ -f "$OUT/$K.done" ] && { echo "[$(date -u +%FT%TZ)] $K: another runner finished it first ($*)"; return; }
    pr="$OUT/claims/.probe.$OWNER.$$"; { echo probe > "$pr" && [ -s "$pr" ]; } 2>/dev/null || { rm -f "$pr"
      echo "[$(date -u +%FT%TZ)] $K: project folder refuses writes, not recording FAIL ($*): STOPPED"; exit 9; }; rm -f "$pr"
    echo "$C FAIL: $*" > "$OUT/$K.fail" && [ -s "$OUT/$K.fail" ] || { echo "[$(date -u +%FT%TZ)] $K: .fail did not read back: STOPPED"; exit 9; }; echo "[$(date -u +%FT%TZ)] $K FAIL: $*"; case "$*" in *oom=split*) ;; *) nf=$((nf+1));; esac; }
  [ "$nf" -ge "${FAILSTOP:-3}" ] && { rm -rf "$OUT/claims/$K.d"; echo "[$(date -u +%FT%TZ)] $OWNER: STOPPED after $nf failed cells in a row (check the setup)"; exit 7; }
  DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL
  MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL; NS=D4Packing.CasePairs.T2f.$SL
  TY=$(echo "${PC%%_*}" | tr T t); BR=${PC#*_b}; BR=${BR%%_*}; CO=${PC##*_k}
  REL=$(awk -F'\t' -v s="$SL" -v t="$TY" -v b="$BR" -v c="$CO" '$3==s && $4==t && $5==b && $6==c {print $2}' "$RUNS/SWEEP_QUEUE.tsv")
  [ -n "$REL" ] || { fail "$SL $PC not in SWEEP_QUEUE"; continue; }
  ok=1; mkdir -p "$DP/Cells"
  for m in Tab CellTab; do s=$RUNS/slices/$SL/$m.lean
    [ -s "$s" ] || { ok=0; fail "no $s"; break; }
    if [ -f "$DP/$m.lean" ]; then cmp -s "$s" "$DP/$m.lean" || { ok=0; fail "$DP/$m.lean differs from $s"; break; }; else cp "$s" "$DP/$m.lean"; fi; done
  [ $ok = 1 ] || continue
  scripts/jaswal_slices/cells/prep_slice.sh "$DEP" "$REL" "$SL" > "$L/prep.log" 2>&1 || { fail "prep_slice ($L/prep.log)"; continue; }
  python3 -I scripts/jaswal_slices/cells/gen_cells.py "$DEP" "$REL" "$TY" "$BR" "$CO" "$L/table.json" --lean "$L/table.lean" --ns "$NS.Cells.$PC" --mod "$MP.Cells.$PC" > "$L/table.log" 2>&1 || { fail "gen_cells ($L/table.log)"; continue; }
  if [ -f "$DP/Cells/$PC.lean" ]; then cmp -s "$L/table.lean" "$DP/Cells/$PC.lean" || { fail "table in the tree differs from gen_cells"; continue; }
  else cp "$L/table.lean" "$DP/Cells/$PC.lean"; fi
  lake build "$MP.Cells.$PC" > "$L/table_build.log" 2>&1 || { fail "table build ($L/table_build.log)"; continue; }
  DU=$(awk -F'\t' -v s="$SL" -v p="$PC" -v c="$C" '$1==s && $2==p && $3==c {print $8; exit}' "$BL")
  case $DU in /*) ;; *) DU=$G4/corner-k16/$DU;; esac
  # the dump extract (29-63 MB) is unpacked on this container's local disk, not in the project folder (12-27: 42 of them
  # there, 1.6 GB), and read back: the gzip stream is tested and the unpacked file's sha256 equals the stream's
  LW=${LOCAL_WORK:-/tmp/bigcell-work}/$OWNER; rm -rf -- "${LW:?}"; mkdir -p "$LW"; D=$LW/dump.tsv; Z=$LW/dump.tsv.gz
  sp4gz() { git -C "${SP4:-/home/user/sp4}" show "origin/claude/project-thread-c1t2gg:results/g4b-bigcell-dumps/$K.dump.tsv.gz" 2>/dev/null; }
  if [ -s "$DU" ]; then cp "$DU" "$Z"
  else cp "${DUMP_MIRROR:-/home/user/sp4/results/g4b-bigcell-dumps}/$K.dump.tsv.gz" "$Z" 2>/dev/null || sp4gz > "$Z"
    # moved since the clone's last fetch (12-26, ord4: 3 cells skipped): fetch once and try again
    gzip -t "$Z" 2>/dev/null || { git -C "${SP4:-/home/user/sp4}" fetch -q origin claude/project-thread-c1t2gg 2>/dev/null; sp4gz > "$Z"; }; fi
  if gzip -t "$Z" 2>/dev/null; then gunzip -c "$Z" > "$D"
    [ "$(gunzip -c "$Z" | sha256sum | cut -c1-64)" = "$(sha256sum < "$D" | cut -c1-64)" ] || { fail "dump extract did not read back from $D (local disk full?)"; continue; }
  else rm -f "$D"; fi
  # no extract here (moved to the mirror and no clone of it in this container): leave the cell to a container with one
  [ -s "$D" ] || { rm -rf "$OUT/claims/$K.d"; rm -f "$D"; echo "[$(date -u +%FT%TZ)] $K SKIPPED: no dump extract here (set SP4= or DUMP_MIRROR=)"; continue; }
  [ "$(awk -F'\t' '$2=="OK"{print $1}' "$D" 2>/dev/null)" = "$C" ] || { fail "dump extract does not hold exactly $C"; continue; }
  # a CLOUD4 cell's small pieces get modules of their own too (SPLIT_HEAVY): in S2400 T000_b0_k000 e183_c0 they made
  # the R part a 62-minute build (its root check alone takes 9 s), over the one-hour restart rule
  # a cell built on an earlier run reports its kept PASS line (PASSREC); one built before that record existed has none,
  # so its .ok is dropped and it is built again rather than failed as a bare SKIP
  [ -f "$L/$C.ok" ] && [ ! -s "$L/$C.pass" ] && rm -f "$L/$C.ok"
  # REDO_DEFER=1 (12-28): build_cells' cached DEFER line (LOG/<cid>.defer) is for sweep restarts; here it replayed a
  # pre-chunk kit's DEFER of S2440 T001_b1_k001 e183_c1 on the chunk kit from the same work dir, with no build tried
  REDO_DEFER=1 PASSREC=1 SPLIT_HEAVY=$([ "$MF" -gt "${CLOUD3_MAXF:-20000}" ] && echo "${CLOUD4_HEAVY:-2000}" || echo "${SPLIT_HEAVY:-6000}") \
  SHARE=0 CORNERS=1 EVAL=1 DONELIST= SPLIT=1 SPLIT_EST=0 SPLIT_TRIES=1 SPLIT_MAXF=$([ "${CHUNK_MAXF:-0}" -gt 0 ] && echo "${CLOUD4_MAXF:-40000}" || { [ "$CL3" = /dev/null ] && echo "${CLOUD_MAXF:-17576}" || echo "${CLOUD3_MAXF:-20000}"; }) \
    bash scripts/jaswal_slices/cells/build_cells.sh "$D" "$SL" "$PC" "$TY" 1 "$L" > "$L/cells.out" 2>&1
  f=$DP/Cells/${PC}_$C.lean; line=$(grep "^$C " "$L/cells.out" | tail -1)
  us=$(echo "$line" | grep -oP ' unsplit=\K[0-9a-f]{64}')
  want=$(awk -F'\t' -v s="$SL" -v p="$PC" -v c="$C" '$1==c && $2==s && $3==p {print $7}' "${PACK_CELLS:-$OUT/PACKED_CELLS_84f2f71.tsv}" 2>/dev/null)
  if [ -z "$us" ] || ! echo "$line" | grep -q "^$C PASS "; then fail "$line"; continue; fi
  # a module generated since kit 78d0faf72ef has 4 heartbeat lines more than the packed one: unsplit0 is its sha without them
  us0=$(echo "$line" | grep -oP ' unsplit0=\K[0-9a-f]{64}')
  [ -z "$want" ] || [ "$us" = "$want" ] || [ "$us0" = "$want" ] || { fail "generated module $us (without the heartbeat lines ${us0:-?}) is not the packed one $want"; continue; }
  [ "$(cat "$L/$C.ok" 2>/dev/null)" = "$(sha256sum "$f" | cut -c1-64)" ] || { fail ".ok does not match the top module"; continue; }
  # the top and part sources, not the chunk modules (6-7 MB each, regenerated from the dump and inside the .tgz anyway)
  for x in "$f" "$DP/Cells/${PC}_$C"_[DPR]*.lean; do case $x in *_P*C[0-9]*.lean) ;; *) cp "$x" "$L/";; esac; done
  # the built cell as a checkpoint tar (ckpt_cells.sh's file set: sources, lib/lean and ir files of the top module and
  # its parts, about 1.2 MB), read back, so the batch that waits for it restores it instead of rebuilding it
  P=$DP/Cells/${PC}_$C; ls "$P".lean "$P"_[DPR]*.lean .lake/build/lib/lean/"$P".* .lake/build/lib/lean/"$P"_[DPR]*.* \
    .lake/build/ir/"$P".* .lake/build/ir/"$P"_[DPR]*.* 2>/dev/null | grep -v '\.setup\.json$' > "$L/files.list"
  [ -f "$OUT/$K.done" ] && { echo "[$(date -u +%FT%TZ)] $K: another runner finished it first"; continue; }
  tar czf "$OUT/$K.tgz.$$.tmp" -T "$L/files.list" && [ "$(tar tzf "$OUT/$K.tgz.$$.tmp" | sort)" = "$(sort "$L/files.list")" ] &&
    [ "$(tar xzOf "$OUT/$K.tgz.$$.tmp" "$f" | sha256sum | cut -c1-64)" = "$(cat "$L/$C.ok")" ] &&
    mv "$OUT/$K.tgz.$$.tmp" "$OUT/$K.tgz" || { rm -f "$OUT/$K.tgz.$$.tmp"; fail "checkpoint tar of the built cell did not read back"; continue; }
  printf '%s %s unsplit=%s engine=%s\n' "$C" "$(cat "$L/$C.ok")" "$us" "$EH" > "$OUT/$K.done"
  # read back: the project folder can refuse new files silently once it is at its file limit (12-26)
  [ -s "$OUT/$K.done" ] && [ "$(cut -d' ' -f2 "$OUT/$K.done")" = "$(cat "$L/$C.ok")" ] && [ -s "$OUT/$K.tgz" ] ||
    { echo "[$(date -u +%FT%TZ)] $K: .done or .tgz did not read back from $OUT: STOPPED (project folder full?)"; exit 9; }
  # the cell's build files are all in the read-back .tgz now: they leave this tree (12-28, g73y8fc: built cells and
  # closes left 7.6 GB in the tree and the disk fell to 1.8 GB); a close of the batch restores them from the tar
  xargs -r rm -f -- < "$L/files.list"
  # the work folder (about 15 files) becomes one tar, cloud-results/logs/<K>.<OWNER>.tgz (file-count limit)
  mkdir -p "$OUT/logs"; rm -f "$D"; tar czf "$OUT/logs/$K.$OWNER.tgz.tmp" -C "$OUT" "$K/$OWNER" &&
    mv "$OUT/logs/$K.$OWNER.tgz.tmp" "$OUT/logs/$K.$OWNER.tgz" && [ -s "$OUT/logs/$K.$OWNER.tgz" ] && rm -rf -- "${L:?}" &&
    rmdir "$OUT/$K" 2>/dev/null; rm -rf -- "${OUT:?}/claims/${K:?}.d"
  nf=0; echo "[$(date -u +%FT%TZ)] $K PASS $(cat "$OUT/$K.done")"
  # CLOSE_BETWEEN=1 (12-27): after each PASS, close at most one PARTIAL batch whose missing cells are all built
  # (bigcell_close.sh, its own close claim, owner <OWNER>-close), in this tree while no cell builds; without the
  # runner's exported CHUNK_MAXF, so the batch builds as the sweep did. Log CLOSE_LOG; its outcome does not stop the runner.
  if [ "${CLOSE_BETWEEN:-0}" = 1 ]; then echo "[$(date -u +%FT%TZ)] $OWNER: close between cells (log ${CLOSE_LOG:-$HOME/close-$OWNER.log})"
    env -u CHUNK_MAXF MAXCLOSE=1 RUNS="$RUNS" DEP="$DEP" WORK="${CLOSE_WORK:-$HOME/work-close-$OWNER}" SP4="${SP4:-/home/user/sp4}" \
      bash scripts/jaswal_slices/cells/bigcell_close.sh "$OWNER-close" "${CLOSE_J:-1}" >> "${CLOSE_LOG:-$HOME/close-$OWNER.log}" 2>&1 < /dev/null; fi
done; r=$?; [ $r = 7 ] && exit 7; [ $r = 9 ] && exit 9; [ $r = 10 ] && exit 10; [ $r = 11 ] && exec bash "$SELF" "$OWNER" "$MAX"
echo "[$(date -u +%FT%TZ)] $OWNER: cloud list walked"
