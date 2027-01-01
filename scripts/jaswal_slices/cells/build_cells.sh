#!/usr/bin/env bash
# Generate and build every cell module of one piece's cell table, J at a time.
# usage: build_cells.sh DUMP SLICE PIECE TNAME J LOGDIR
# Restart-proof: LOGDIR (keep it in the project folder) gets CID.ok = sha256 of the module that checked
# with exit 0 and no `error` (built by `lake build`, so the dispatch module finds its .olean); a cell whose .ok matches its module is skipped. Each cell is one module of
# about a minute, so a restart loses at most the cells in flight.
set -u
# cell builds are the memory kill's first choice (oom_score_adj 1000, inherited by lake and lean), so a cell over its
# estimate is killed itself rather than another driver's dump, gate or axiom check beside it (12-26: helper 8 batches
# 193, 194, 216 failed that way). Its own OOM retry handles it as before.
echo 1000 > /proc/self/oom_score_adj 2>/dev/null || true
DUMP=$1; SL=$2; PC=$3; TN=$4; J=$5; LOG=$6
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL.Cells
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL/Cells
NS=D4Packing.CasePairs.T2f.$SL.Cells.$PC
mkdir -p "$LOG"
# memory gate. memtry EST PID: reserve EST MB under PID (the cell's own shell, alive for the whole build; a
# reservation of a dead pid is dropped) if the reservations fit in MEMBUDGET and the memory cgroup has room, or
# if nothing is reserved; fails otherwise. A request waiting over 5 min (file in /tmp/g4b_wait.d) holds off
# every younger request, even when nothing is reserved, so large cells are not starved by small ones.
memtry() {
  mkdir -p ${G4B_TMP:-/tmp}/g4b_mem.d ${G4B_TMP:-/tmp}/g4b_wait.d
  # (12-31, l223 after a container restart) /tmp outlives a restart, and a dead build's pid can come back as another
  # process's thread, which kill -0 accepts: a 5,520 MB reservation held two slots for 18 min. A reservation or wait file
  # holds "<value> <start>", <start> being its holder's start time in clock ticks since boot (/proc/<pid>/stat field 22,
  # no wall clock: a file's mtime on drvfs is the Windows clock, 49 s off WSL's, 12-31 PC). It counts only while that
  # pid is a process (Tgid = pid) with that same start time; a file of an older kit (one field) as before (kill -0)
  [ "$(flock ${G4B_TMP:-/tmp}/g4b_mem.lock bash -c 'alive() { kill -0 "$1" 2>/dev/null || return 1
      [ "$(awk "/^Tgid:/{print \$2}" /proc/$1/status 2>/dev/null)" = "$1" ] || return 1
      local w; w=$(cut -s -d" " -f2 "$2" 2>/dev/null); [ -z "$w" ] || [ "$w" = "$(awk "{sub(/.*\\) /, \"\"); print \$20}" /proc/$1/stat 2>/dev/null)" ]; }
    u=0; for r in ${G4B_TMP:-/tmp}/g4b_mem.d/*; do [ -f "$r" ] || continue; p=${r##*/}
      if alive "$p" "$r"; then v=$(cut -d" " -f1 "$r" 2>/dev/null); u=$(( u + ${v:-0} )); else rm -f "$r"; fi; done
    now=$(date +%s); mine=$(cut -d" " -f1 ${G4B_TMP:-/tmp}/g4b_wait.d/$2 2>/dev/null); mine=${mine:-$now}
    for w in ${G4B_TMP:-/tmp}/g4b_wait.d/*; do [ -f "$w" ] || continue; p=${w##*/}; alive "$p" "$w" || { rm -f "$w"; continue; }
      t=$(cut -d" " -f1 "$w" 2>/dev/null); [ -n "$t" ] || continue; [ "$p" != "$2" ] && [ $(( now - t )) -gt 300 ] && [ "$t" -lt "$mine" ] && bl=1; done
    m=/sys/fs/cgroup/memory$(awk -F: "\$2==\"memory\"{print \$3}" /proc/self/cgroup)/memory.stat
    if [ -f "$m" ]; then a=$(awk "/^hierarchical_memory_limit /{l=\$2} /^total_rss /{r=\$2} END{print int((l-r)/1048576)-1500}" "$m")
      lim=$(awk "/^hierarchical_memory_limit /{print int(\$2/1048576)-1500}" "$m")
    else a=$(awk "/MemAvailable/{print int(\$2/1024)}" /proc/meminfo); lim=${MEMBUDGET:-10500}; fi
    # an eldest waiter (older than 300 s) holds off younger requests, except a small one (<= 2000 MB) while a big
    # build (ledger >= BACKFILL_AT, 4000 MB since 12-25 07:10Z, was 8000: a 6 GB build beside a 10 GB eldest left 3 of
    # 4 cores idle) holds the memory the eldest needs anyway: it fits under the hard cap (cgroup limit
    # less 1500) and the cgroup room now; once the big build ends the ledger drops below BACKFILL_AT, no new small build
    # starts, and the eldest goes next (backfill, 12-24 19:20Z; the same small build may also start past MEMBUDGET
    # with no waiter)
    sm=0; [ "$1" -le 2000 ] && [ "$u" -ge "${BACKFILL_AT:-4000}" ] && [ $(( u + $1 )) -le "$lim" ] && [ "$a" -ge "$1" ] && sm=1
    [ "${bl:-0}" = 1 ] && [ "$sm" = 0 ] && exit 0
    if { [ $(( u + $1 )) -le "${MEMBUDGET:-10500}" ] && [ "$a" -ge "$1" ]; } || [ "$u" = 0 ] || [ "$sm" = 1 ]; then
      echo "$1 $(awk "{sub(/.*\\) /, \"\"); print \$20}" /proc/$2/stat 2>/dev/null)" > ${G4B_TMP:-/tmp}/g4b_mem.d/$2; rm -f ${G4B_TMP:-/tmp}/g4b_wait.d/$2; echo 1; fi' _ "$1" "$2")" = 1 ]
}
# a build slot (at most SLOTS builds at once in this container) and a memory reservation, both or neither
# (a slot is not held while waiting for memory)
slotmem() {
  [ -f ${G4B_TMP:-/tmp}/g4b_wait.d/$2 ] || { mkdir -p ${G4B_TMP:-/tmp}/g4b_wait.d; echo "$(date +%s) $(awk '{sub(/.*\) /, ""); print $20}' /proc/$2/stat 2>/dev/null)" > ${G4B_TMP:-/tmp}/g4b_wait.d/$2; }
  while :; do
    for k in $(seq 1 "${SLOTS:-3}"); do exec {fd}>${G4B_TMP:-/tmp}/g4b_slot.$k; if flock -n $fd; then
      if memtry "$1" "$2"; then SLOTFD=$fd; return; fi; exec {fd}>&-; break; fi; exec {fd}>&-; done
    sleep 10; done
}
# a cell DEFERred after its memory tries (oom=3, oom=fallback, oom=split) gets LOG/<cid>.defer with its result line, and a
# restart repeats that line instead of the tries (12-27, helper 8: after a restart batch 335 re-ran 21 such cells, 3 tries
# of about 10 min each, about 3.5 h); a valid .ok still wins, and REDO_DEFER=1 tries them again
one() {
  local out
  if [ "${REDO_DEFER:-0}" != 1 ] && [ -f "$LOG/$1.defer" ] && [ ! -f "$LOG/$1.ok" ]; then cat "$LOG/$1.defer"; return; fi
  out=$(one_ "$@"); [ -n "$out" ] && echo "$out"
  case "$(printf '%s\n' "$out" | tail -n 1)" in "$1 DEFER oom="[3fs]*) printf '%s\n' "$out" | tail -n 1 > "$LOG/$1.defer";; esac
}
one_() {
  cid=$1; f=$DP/${PC}_$cid.lean
  if [ -f "$LOG/$cid.ok" ] && [ -f "$f" ] && [ -f ".lake/build/lib/lean/$DP/${PC}_$cid.olean" ] && [ "$(cat "$LOG/$cid.ok")" = "$(sha256sum "$f" | cut -c1-64)" ] && { [ "${2:-0}" = 0 ] || grep -q "^theorem cellAt" "$f"; }; then
    if [ "${PASSREC:-0}" = 1 ] && [ -s "$LOG/$cid.pass" ]; then cat "$LOG/$cid.pass"; else echo "$cid SKIP"; fi; return; fi
  # DEFER_CELLS="<slice>_<piece>_<cid> ..." (12-31, rebuild of batches with cloud-built big cells): not built here but
  # DEFERred at once as big cells, so the close (bigcell_close.sh) restores the cloud-built tar, the module the sweep used
  case " ${DEFER_CELLS:-} " in *" ${SL}_${PC}_$cid "*) echo "$cid DEFER oom=0 est=0 tier=big"; return;; esac
  G="python3 -I scripts/jaswal_slices/cells/gen_cellfex.py $DUMP $cid $f --mod $MP.${PC}_$cid --slice $SL --cells $MP.$PC --cellns $NS --tname $TN --stats $LOG/$cid.json"
  # precision tiers: default fields (fast fail at 2500 boxes: every tier-1 pass so far used at most 1,293, and a failing
  # tier-1 try at 8000 cost about 60 s of a tier-2 cell's generation), then wide fields, then (CORNERS=1 only) the
  # value bits of a near-tangent corner (B about 56, c37/C37_RESULT.md) and, since 12-25, a packed word wide enough
  # for the multiplier leaves of degree-16 corners (--wextra 32 --Cm 32, g4/corner-k16/rule/RULE.md); a cell failing it
  # is DEFERred to the corner list (tier=3), as is a cell failing tier 2 when CORNERS=0
  # eval form (EvalNat + FastNet: every net computed while elaborating and stored in the .olean as a numeral, the
  # kernel checks unchanged; source 13-22 kB against 374-816 kB, private memory at or below the stored form on
  # degree 16 incl. grouped cells, g4/small/DEG16_TEST.md) for every slice (EVAL=1, default); tier-3 corner cells
  # stay stored (not tested). EVAL=0: the small form below degree 16 (SMALL=1), stored for degree 16.
  sm=0; FF=""
  if [ "${EVAL:-1}" = 1 ]; then sm=1; FF=" --eval"
  elif [ "${SMALL:-1}" = 1 ] && ! echo "$SL" | grep -qE "^(${D16:-S2355|S2385|S2400|S2420|S2430|S2440})$"; then sm=1; FF=" --small"; fi
  # STORED_CELLS="<slice>_<piece>_<cid> ..." (12-29, PC rebuild of batch 013): these cells are generated in the stored
  # form from the start. The sweep built them stored after the eval form was killed for memory (fallback below), so a
  # rebuild on a bigger machine made the eval module and REBUILD_CHECK read DIFFERS (S2330 T001_b1_k100 e183_c0)
  case " ${STORED_CELLS:-} " in *" ${SL}_${PC}_$cid "*) sm=0; FF="";; esac
  G="$G$FF"
  g0=$(date +%s); tier=1
  # TIER2_CELLS="<slice>_<piece>_<cid> ..." (12-30, PC rebuild of batch 062 S2300 T001_b1_k100 e184_c0/e188_c0): these
  # cells skip tier 1. The sweep built them at tier 2 (its cells.prev: tier=2 form=eval) though tier 1 passes on a rebuild
  t1=1; case " ${TIER2_CELLS:-} " in *" ${SL}_${PC}_$cid "*) t1=0;; esac
  { [ $t1 = 1 ] && $G --max-boxes ${T1BOXES:-2500} > "$LOG/$cid.gen" 2>&1; } || { tier=2; $G --Br 44 --Bp 60 > "$LOG/$cid.gen" 2>&1; } || {
    # OLDT3_CELLS="<slice>_<piece>_<cid> ..." (12-29, PC rebuild of batch 016 e1_c0): tier 3 as before 2225ebc89d
    # (12-25 06:12Z), the plain --Br 64 --Bp 80 --depth 60 --max-boxes 150000; the sweep built such cells that way
    T3=${TIER3:---Br 64 --Bp 80 --wextra 32 --Cm 32 --depth 60 --max-boxes 150000}
    case " ${OLDT3_CELLS:-} " in *" ${SL}_${PC}_$cid "*) T3="--Br 64 --Bp 80 --depth 60 --max-boxes 150000";; esac
    if [ "${CORNERS:-0}" = 1 ]; then tier=3; [ $sm = 1 ] && { sm=0; G=${G%$FF}; }; $G $T3 > "$LOG/$cid.gen" 2>&1 ||
      $G --Br 64 --Bp 80 --depth 60 --max-boxes 150000 > "$LOG/$cid.gen3" 2>&1 && { [ -s "$LOG/$cid.gen3" ] && mv -f "$LOG/$cid.gen3" "$LOG/$cid.gen"; true; } || {
      echo "$cid DEFER fail=$(python3 -I -c 'import json,sys; s=json.loads(open(sys.argv[1]).readline())["stats"]; print("%d boxes=%d" % (s["fail"], s["boxes"]))' "$LOG/$cid.gen" 2>/dev/null) tier=3"; return; }
    else echo "$cid DEFER fail=$(python3 -I -c 'import json,sys; s=json.loads(open(sys.argv[1]).readline())["stats"]; print("%d boxes=%d" % (s["fail"], s["boxes"]))' "$LOG/$cid.gen" 2>/dev/null)"; return; fi; }
  scripts/jaswal_slices/cells/k16.sh "$SL" "$f" > "$LOG/$cid.k16" 2>&1 || { echo "$cid GENFAIL k16"; return; }
  gs=$(( $(date +%s) - g0 ))
  s=$(date +%s)
  # memory: a build reserves an estimate of its peak (measured 12-24: 5.3 GB at 4,913 root-grid coefficients,
  # 8.2 GB at 7,225; estimate 1.2 MB a coefficient + 500 MB) and starts only while the reservations of this
  # container fit in MEMBUDGET MB and the memory cgroup (limit - rss - 1500 MB) covers it (older drivers do not reserve); tier 3 cells build alone (exclusive lock, which also holds off older drivers)
  read -r nn dg < <(python3 -I -c "import json,sys; j=json.load(open(sys.argv[1])); s=j['shape']; print(s[0]*s[1]*s[2], max(max(p['dg']) for p in j['pieces']))" "$LOG/$cid.json")
  if [ $tier = 3 ]; then lk=-x; else lk=-s; fi
  # reservations count private (anon) memory: peak RSS less the mapped .olean files, which concurrent builds share
  # (about 1.2-2.5 GB; sampled 12-24: anon 9.8 of 11.1 GB, 5.9 of 8.3, 2.4 of 4.9). Estimate = RSS estimate
  # (1.2 MB a coefficient + 500 MB) less 2000 MB; floor 3000 MB for degree-16 kernels, 1000 MB otherwise
  est=$(( nn * 12 / 10 + 500 - 2000 )); fl=1000; [ "$dg" -ge 15 ] && fl=3000; [ $est -lt $fl ] && est=$fl; mkdir -p /tmp/g4b_mem.d
  [ "$FF" = " --small" ] && [ $sm = 1 ] && est=$(( est * 18 / 10 ))   # small form: 1.7x private memory measured (S2275 e20_c0); eval: as stored
  # CPU of the build itself (user+sys of lake and lean), not wall time: lock waiting is not counted
  # at most SLOTS (default 3) cell builds at once in this container, whatever the number of drivers
  # an estimate over BIGCELL_EST MB goes to the big-cell list untried: every cell at 15,300 coefficients (estimate
  # 16,860) was killed at about 13 GB on all three tries, each holding the whole container for 8-12 min (helper 4,
  # S2440 T001_b1_k011, 12 cells); the largest that passed in a 15 GB container had 16,346 (e191_c0)
  # since 12-25 21:30Z such a cell is split by check instead (split_cell.py; g4/bigcell/SPLIT.md: e169_c0, killed at
  # 13.7 GB unsplit, builds as parts peaking at 12.2 GB): its parts build one at a time, each under its own reservation.
  # A cell whose largest piece net has over SPLIT_MAXF fields (12,000: measured 11,700 -> 10.7 GB, 11,310 -> 12.2 GB,
  # 17,576 killed past 12.4 GB) still goes to the big-cell list untried. SPLIT=0: the former rule.
  # SPLIT_EST (default BIGCELL_EST): split above this estimate (bigcell_cloud.sh: 0, every cell it runs is split)
  if [ "$est" -gt "${SPLIT_EST:-${BIGCELL_EST:-16500}}" ]; then
    mf=$(python3 -I scripts/jaswal_slices/cells/split_cell.py "$f" "$MP.${PC}_$cid" --fields) || { echo "$cid GENFAIL split"; return; }
    if { [ "${SPLIT:-1}" != 1 ] && [ "$est" -gt "${BIGCELL_EST:-16500}" ]; } || [ "$mf" -gt "${SPLIT_MAXF:-12000}" ]; then echo "$cid DEFER oom=0 est=$est,maxf=$mf tier=big"; return; fi
    # in a sweep driver (beside other drivers and their gates) a piece net over SPLIT_LOCAL_MAXF fields (10,000) is
    # not tried: such parts took 12-19 GB and their memory kills took out other drivers' builds and gates (12-26
    # helper 8, batches 193 and 194). The cell goes to the big-cell list, and from there to a cloud runner, which runs
    # alone (it sets SPLIT_EST=0 and so skips this rule).
    if [ "${SPLIT_EST-x}" != 0 ] && [ "$mf" -gt "${SPLIT_LOCAL_MAXF:-10000}" ]; then echo "$cid DEFER oom=0 est=$est,maxf=$mf tier=big"; return; fi
    [ "${SPLIT:-1}" = 1 ] && { splitbuild; return; }; fi
  me=$BASHPID; slotmem "$est" "$me"; fd=$SLOTFD; fb=0
  # a build killed for memory (lean exit 137) is retried, at most twice, after the others have had a minute
  for try in 1 2 3; do
    cpu=$( { TIMEFORMAT='%U %S'; time flock $lk /tmp/g4b_build.lock lake build "$MP.${PC}_$cid" > "$LOG/$cid.log" 2>&1; } 2>&1 ); lrc=$?
    # killed for memory: lean's exit 137 in the log, or lake itself killed (exit 137, nothing in the log: 12-25 11:42Z,
    # S2330 T001_b1_k100 e183_c0 was reported FAIL with only warnings in its log)
    [ $lrc = 137 ] && echo "lake exited with code 137 (killed)" >> "$LOG/$cid.log"
    grep -q "exited with code 137" "$LOG/$cid.log" || break; echo "$(date -u +%T) $cid OOMRETRY try=$try" >> "$LOG/oomretry.log"
    # an eval- or small-form cell that runs out of memory is regenerated in the stored form (same tier) and built again
    if [ $sm = 1 ]; then sm=0; fb=1; G=${G%$FF}; echo "$(date -u +%T) $cid STORED fallback" >> "$LOG/oomretry.log"
      case $tier in 1) $G --max-boxes ${T1BOXES:-2500};; *) $G --Br 44 --Bp 60;; esac > "$LOG/$cid.gen" 2>&1 || break
      # the regenerated module needs the degree-16 conversion too (12-25: S2355 T001_b1_k011 e170_c0 failed on
      # fastTab.matchesK16 vs matches, its stored fallback had not been through k16.sh)
      scripts/jaswal_slices/cells/k16.sh "$SL" "$f" > "$LOG/$cid.k16" 2>&1 || { echo "$cid GENFAIL k16"; exec {fd}>&-; rm -f ${G4B_TMP:-/tmp}/g4b_mem.d/$me; return; }; fi
    sleep 60; done
  exec {fd}>&-; rm -f ${G4B_TMP:-/tmp}/g4b_mem.d/$me
  # killed for memory on every try (stored fallback included): too big for this container, not a wrong cell.
  # DEFERred to the big-cell list (defer_cells.sh) for a machine with more memory; the piece ends PARTIAL (12-25,
  # S2440 T001_b1_k011 e169-e171: 15,300 coefficients, killed at 12.2-13.1 GB in a 15 GB container)
  grep -q "exited with code 137" "$LOG/$cid.log" && { echo "$cid DEFER oom=3 est=$est tier=big"; return; }
  rc=0; grep -q "Build completed successfully" "$LOG/$cid.log" || rc=1
  cpu=$(echo "$cpu" | awk '{printf "%d", $1+$2}')
  if [ $rc -eq 0 ] && ! grep -q "error" "$LOG/$cid.log"; then sha256sum "$f" | cut -c1-64 > "$LOG/$cid.ok"; [ -n "${DONELIST:-}" ] && echo "$cid $(cat "$LOG/$cid.ok")" >> "$DONELIST"; st=PASS; else st=FAIL; fi
  # the stored fallback of a cell killed for memory that then fails otherwise (12-26, batch 327, S2310 T000_b0_k000
  # e146_c0/e147_c0: heartbeat timeouts in the hp/hqB aggregators of the stored form) is a big cell, not a wrong one:
  # DEFERred to the big-cell list like a cell killed on every try, where a cloud runner builds it split, in eval form
  [ $st = FAIL ] && [ $fb = 1 ] && { echo "$cid DEFER oom=fallback est=$est tier=big"; return; }
  # unsplit0 (as in splitbuild): sha of the module without the heartbeat lines kit 78d0faf72ef added, the sha a kit before
  # it gives; a rebuild of an old batch is checked against it (run_piece3.sh REBUILD_OF)
  us0=$(grep -vxF -e '-- one membership case per piece: the default budget runs out near 7 pieces (batch 344, 10 pieces)' -e 'set_option maxHeartbeats 4000000 in' "$f" | sha256sum | cut -c1-64)
  echo "$cid $st rc=$rc secs=$(( $(date +%s) - s )) cpu=$cpu gen=$gs tier=$tier form=$([ $sm = 1 ] && echo ${FF# --} || echo stored) unsplit0=$us0"
}
# a cell split by check (called from one(): cid f est mf tier gs sm FF set). Parts build in split_cell.py's order (D, R,
# P<i>, top), each alone in its lake build under a reservation: D and top 1500 MB; R 1.3 MB a field of its largest piece
# or 3000 + est/10 for the root checks (e169: 3.4 GB; e191: 4.4 GB), whichever is more; P<i> 1.1 MB a field. A part
# killed for memory twice sends the cell to the big-cell list with the unsplit module put back. The cell's .ok is the
# sha of the top module, which carries the sha of each part.
splitbuild() {
  local s c p pe me fd mod mods ths big cpu=0 r ok=1 us us0
  cp -f "$f" "$LOG/$cid.unsplit.lean"
  python3 -I scripts/jaswal_slices/cells/split_cell.py "$f" "$MP.${PC}_$cid" --heavy "${SPLIT_HEAVY:-6000}" > "$LOG/$cid.split" || { echo "$cid GENFAIL split"; return; }
  s=$(date +%s); : > "$LOG/$cid.log"
  # CHUNK_MAXF=N (12-27, cloud runners): a piece over N fields is first rebuilt by chunk_piece.py as chunk modules
  # P<i>C<j> (consecutive matrices of its g3 node, at most CHUNK_ENTRIES entries each, every value checked by the kernel)
  # and a joining P<i>; each chunk builds alone under a CHUNK_RES MB reservation (S2400 T000_b0_k000 e183_c0 piece 5,
  # 39,304 fields: 9 chunks at 3.5-11.9 GB, join 6.8 GB, where the unchunked piece needs about 58 GB)
  while IFS=$'\t' read -r mod ths big; do
   p=${mod#"$MP.${PC}_$cid"}; p=${p#_}; mods=$mod
   # both engines' pieces are chunked: bindFExScaledK16 (k = 16, FastFEx16Chunk) and the plain bindFExScaled (k <= 15,
   # FastFExChunk; 12-27: plain 27,000-field pieces built whole took 22-29+ GB, S2310 T000_b0_k111 e183_c3 and _c5 killed)
   if [ "${CHUNK_MAXF:-0}" -gt 0 ] && [ "${p#P}" != "$p" ] && [ "$big" -gt "$CHUNK_MAXF" ]; then
     lake build MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFEx16Chunk \
       MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFExChunk > "$LOG/$cid.part.log" 2>&1 &&
       python3 -I scripts/jaswal_slices/cells/chunk_piece.py "$f" "$MP.${PC}_$cid" "${p#P}" --max-chunk-fields "${CHUNK_ENTRIES:-300}" > "$LOG/$cid.chunks.$p" 2>> "$LOG/$cid.part.log" ||
       { { echo "== chunking of part $p failed"; cat "$LOG/$cid.part.log"; } >> "$LOG/$cid.log"; ok=0; break; }
     mods=$(cut -f1 "$LOG/$cid.chunks.$p"); fi
   for mod in $mods; do
    p=${mod#"$MP.${PC}_$cid"}; p=${p#_}
    case $p in
      R) pe=$(( big * 13 / 10 )); r=$(( 3000 + est / 10 )); [ $pe -lt $r ] && pe=$r;;
      # a k <= 15 chunk or join (imports FastFExChunk) reserves CHUNK_RES15: 12-27 S2300 e183_c1 P1 plain chunks and join
      # peaked at 4.0-6.2 GB, and 12,500 MB made each wait for an empty ledger (S2310 k111 e183_c3: 40 min before P1C1)
      P*C*) pe=${CHUNK_RES:-12500}; grep -q 'T2a.FastFExChunk$' "${f%.lean}_$p.lean" && pe=${CHUNK_RES15:-7500};;
      P*) pe=$(( big * 11 / 10 )); [ "${CHUNK_MAXF:-0}" -gt 0 ] && [ "$mods" != "$mod" ] && { pe=${CHUNK_RES:-12500}
            grep -q 'T2a.FastFExChunk$' "${f%.lean}_${p}C1.lean" 2>/dev/null && pe=${CHUNK_RES15:-7500}; };;
      *) pe=1500;;
    esac
    me=$BASHPID; slotmem "$pe" "$me"; fd=$SLOTFD
    for try in $(seq 1 "${SPLIT_TRIES:-2}"); do   # bigcell_cloud.sh: 1 (alone in its container, a retry is the same run)
      c=$( { TIMEFORMAT='%U %S'; time flock -s /tmp/g4b_build.lock lake build "$mod" > "$LOG/$cid.part.log" 2>&1; } 2>&1 ); lrc=$?
      [ $lrc = 137 ] && echo "lake exited with code 137 (killed)" >> "$LOG/$cid.part.log"
      grep -q "exited with code 137" "$LOG/$cid.part.log" || break; echo "$(date -u +%T) $cid OOMRETRY part=${p:-top} try=$try" >> "$LOG/oomretry.log"; sleep 60; done
    exec {fd}>&-; rm -f ${G4B_TMP:-/tmp}/g4b_mem.d/$me
    { echo "== split part ${p:-top} reserve=$pe MB"; cat "$LOG/$cid.part.log"; } >> "$LOG/$cid.log"
    cpu=$(( cpu + $(echo "$c" | awk '{printf "%d", $1+$2}') ))
    if grep -q "exited with code 137" "$LOG/$cid.part.log"; then
      mv -f "$LOG/$cid.unsplit.lean" "$f"; rm -f "$DP/${PC}_${cid}"_[DPR]*.lean
      echo "$cid DEFER oom=split:${p:-top} est=$est,maxf=$mf tier=big"; return; fi
    grep -q "Build completed successfully" "$LOG/$cid.part.log" && ! grep -q "error" "$LOG/$cid.part.log" || { ok=0; break; }
   done; [ $ok = 1 ] || break
  done < "$LOG/$cid.split"
  us=$(sha256sum "$LOG/$cid.unsplit.lean" | cut -c1-64)
  # unsplit0 = sha of the generated module without the heartbeat lines kit 78d0faf72ef added, i.e. the module a kit before it
  # generates: cells packed for the PC before that kit carry that sha (12-27, ordlx-cloud: S2400 T001_b1_k010 e191_c2)
  us0=$(grep -vxF -e '-- one membership case per piece: the default budget runs out near 7 pieces (batch 344, 10 pieces)' -e 'set_option maxHeartbeats 4000000 in' "$LOG/$cid.unsplit.lean" | sha256sum | cut -c1-64)
  rm -f "$LOG/$cid.part.log" "$LOG/$cid.unsplit.lean"
  if [ $ok = 1 ]; then sha256sum "$f" | cut -c1-64 > "$LOG/$cid.ok"; [ -n "${DONELIST:-}" ] && echo "$cid $(cat "$LOG/$cid.ok")" >> "$DONELIST"; st=PASS; rc=0; else st=FAIL; rc=1; fi
  ln="$cid $st rc=$rc secs=$(( $(date +%s) - s )) cpu=$cpu gen=$gs tier=$tier form=$([ $sm = 1 ] && echo ${FF# --} || echo stored) split=$(( $(wc -l < "$LOG/$cid.split") - 1 )) unsplit=$us unsplit0=$us0"
  # PASSREC=1 (cloud runner): the PASS line is kept as <cid>.pass, so a cell found built on resume reports it again
  # (12-27, S2400 T001_b1_k011 e189_c0: built, its pack refused by the full folder, then failed as a bare SKIP)
  [ "${PASSREC:-0}" = 1 ] && [ $st = PASS ] && echo "$ln" > "$LOG/$cid.pass"
  echo "$ln"
}
# cells of the piece with the same content key (share.py: cell, tight caps, cap data, type) are built once: the
# first in table order is the host (full module, `cellAt`), each later one a thin module citing it (gen_wrap.py)
wrap() {
  cid=$1; host=$2; f=$DP/${PC}_$cid.lean
  if [ -f "$LOG/$cid.ok" ] && [ -f "$f" ] && [ -f ".lake/build/lib/lean/$DP/${PC}_$cid.olean" ] && [ "$(cat "$LOG/$cid.ok")" = "$(sha256sum "$f" | cut -c1-64)" ]; then
    echo "$cid SKIP"; return; fi
  # a host that was DEFERred (killed for memory, or failed generation) takes its wrapped cells along to the same list,
  # with the host's fields (same content key, so the same size); a big-cell wrap is noted oom=host:<host>. Before this
  # (12-26, batch 325) such a cell was NOHOST, so the piece failed instead of ending PARTIAL and no extract was written
  if [ ! -f "$LOG/$host.ok" ]; then hl=$(grep "^$host DEFER " "$LOG/hosts.res" 2>/dev/null | tail -n 1)
    if [ -n "$hl" ]; then set -- ${hl#* DEFER }
      if [ "${3:-}" = tier=big ]; then echo "$cid DEFER oom=host:$host $2 tier=big"; else echo "$cid DEFER $*"; fi; return; fi
    echo "$cid NOHOST host=$host"; return; fi
  python3 -I scripts/jaswal_slices/cells/gen_wrap.py "$f" --mod "$MP.${PC}_$cid" --slice "$SL" --cells "$MP.$PC" \
    --cellns "$NS" --tname "$TN" --cid "$cid" --host "$host" || { echo "$cid GENFAIL wrap"; return; }
  scripts/jaswal_slices/cells/k16.sh "$SL" --wrap "$f" > "$LOG/$cid.k16" 2>&1 || { echo "$cid GENFAIL k16"; return; }
  s=$(date +%s); me=$BASHPID; slotmem 1500 "$me"; fd=$SLOTFD
  # a wrap is small, so a memory kill is a bystander kill (12-27, helper 7, batch 341: S2385 T000_b0_k000 e142_c0
  # killed after 25 s while big cells built, which failed the batch): retried up to twice, a minute apart, as one() does
  for try in 1 2 3; do
    cpu=$( { TIMEFORMAT='%U %S'; time flock -s /tmp/g4b_build.lock lake build "$MP.${PC}_$cid" > "$LOG/$cid.log" 2>&1; } 2>&1 ); lrc=$?
    [ $lrc = 137 ] && echo "lake exited with code 137 (killed)" >> "$LOG/$cid.log"
    grep -q "exited with code 137" "$LOG/$cid.log" || break; echo "$(date -u +%T) $cid OOMRETRY wrap try=$try" >> "$LOG/oomretry.log"; sleep 60; done
  exec {fd}>&-; rm -f ${G4B_TMP:-/tmp}/g4b_mem.d/$me
  rc=0; grep -q "Build completed successfully" "$LOG/$cid.log" || rc=1
  cpu=$(echo "$cpu" | awk '{printf "%d", $1+$2}')
  if [ $rc -eq 0 ] && ! grep -q "error" "$LOG/$cid.log"; then sha256sum "$f" | cut -c1-64 > "$LOG/$cid.ok"; [ -n "${DONELIST:-}" ] && echo "$cid $(cat "$LOG/$cid.ok")" >> "$DONELIST"; st=PASS; else st=FAIL; fi
  echo "$cid $st rc=$rc secs=$(( $(date +%s) - s )) cpu=$cpu gen=0 tier=wrap host=$host"
}
onerec() { one "$@" | tee -a "$LOG/hosts.res"; }
# pool J FN: FN on each input line (up to two words), at most J at once, each in its own subshell
pool() { local n=$1 f=$2 a b; while read -r a b; do while [ "$(jobs -rp | wc -l)" -ge "$n" ]; do wait -n; done; ( set +u; $f "$a" $b ) & done; wait; }   # set +u: as under the former xargs bash -c
export -f memtry slotmem one one_ onerec wrap splitbuild; export DUMP SL PC TN DP MP NS LOG DONELIST
awk -F'\t' '$2=="OK"{print $1}' "$DUMP" > "$LOG/ok.list"
if [ "${SHARE:-1}" = 1 ] && [ -f "$LOG/table.json" ]; then
  python3 -I scripts/jaswal_slices/cells/share.py "$LOG/table.json" "$LOG/share" || exit 1
  # host of each OK cell = first OK cell with its key; pairs (cid host), host lines have cid = host
  awk -F'\t' 'NR==FNR{ok[$1]=1; next} ($1 in ok){ if(!($2 in h)) h[$2]=$1; print $1, h[$2] }' "$LOG/ok.list" "$LOG/share/share.tsv" > "$LOG/hosts.txt"
  [ "$(wc -l < "$LOG/hosts.txt")" = "$(wc -l < "$LOG/ok.list")" ] || { echo "share: cell sets differ"; exit 1; }
  # a host needs `cellAt` only while one of its later cells has no valid .ok (modules built before sharing lack it)
  python3 -I scripts/jaswal_slices/cells/share_need.py "$LOG/hosts.txt" "$LOG" "$DP/$PC" ".lake/build/lib/lean/$DP/$PC" > "$LOG/hosts_need.txt" || exit 1
  # ONLY=<file of cell ids>: just those cells (run_piece2.sh's second pass over cells with no result line)
  # each cell runs in its own background subshell (pool of J): a worker killed by the OOM killer only loses its own
  # cell. xargs stops at the first child killed by a signal, which left the rest of the piece untried (helper 1,
  # batch 010: 13 cells)
  if [ -n "${ONLY:-}" ]; then awk 'NR==FNR{k[$1]=1; next} ($1 in k)' "$ONLY" "$LOG/hosts_need.txt" > "$LOG/hosts_need.only"; mv "$LOG/hosts_need.only" "$LOG/hosts_need.txt"; fi
  # each host's result line is kept in hosts.res too, for wrap() (a deferred host's wrapped cells are deferred with it)
  [ -z "${ONLY:-}" ] && rm -f "$LOG/hosts.res"
  pool "$J" onerec < "$LOG/hosts_need.txt"
  awk '$1!=$2{print $1, $2}' "$LOG/hosts.txt" | { if [ -n "${ONLY:-}" ]; then awk 'NR==FNR{k[$1]=1; next} ($1 in k)' "$ONLY" -; else cat; fi; } |
    pool "$J" wrap
else
  { if [ -n "${ONLY:-}" ]; then grep -Fxf "$ONLY" "$LOG/ok.list"; else cat "$LOG/ok.list"; fi; } | pool "$J" one
fi
