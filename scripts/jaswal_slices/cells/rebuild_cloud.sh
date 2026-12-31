#!/usr/bin/env bash
# Cloud rebuild of DONE sweep batches (12-29, beside the PC walker). Run from the atlas-lean root at KIT_COMMIT.
# usage: rebuild_cloud.sh OWNER J LIST
#   LIST: file whose lines start with a batch number (the SWEEP_QUEUE.tsv number); '#' lines and blanks ignored.
# env: RUNS (this box's runs root, e.g. g4/g4b_rebuild_cloudA), WORK, DEP as for sweep.sh;
#      REBUILD_DIR (default g4/g4b_runsB: the sweep's done.tsv per batch, read by run_piece3.sh REBUILD_CHECK);
#      STORED_TSV (default g4/REBUILD_STORED_CANDIDATES.tsv: batch<TAB>cell rows, generated stored from the start);
#      OLEANS_DIR (default g4/oleans, where the olean mover picks the per-batch tars up).
# Per batch: sweep.sh OWNER J n n (claim, prep, run_piece3 with REBUILD_DIR: DONE only if every cell is the
# sweep's sha or its heartbeat-only twin). If the rebuild check fails and every DIFFERS cell was built at tier 1
# or 2 in the eval form, those cells are regenerated once in the stored form (STORED_CELLS: the sweep's
# memory fallback, batch 013 e183_c0) and the batch rerun; any other failure, or a second DIFFERS, stops the
# box (exit 8) with the batch named in RUNS/claims/<n>.failed and REBUILD_CHECK.tsv kept.
# Restart-proof: a DONE batch is skipped; sweep.sh resumes its own claim; ckpt_loop.sh (start it beside this, same
# RUNS and WORK) saves built cells every 20 min, run_piece2 restores them: a restart loses under 30 min.
# A batch whose olean tar already exists (parts in OLEANS_DIR or a row in OLEANS_DIR/MOVED.tsv) is not rebuilt.
set -u
OWNER=$1; J=$2; LIST=$3
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
G4=/mnt/project-files/board-1215-sidework/BB7-T2f/g4
RUNS=${RUNS:?set RUNS to the runs root of this box}; export RUNS
export REBUILD_DIR=${REBUILD_DIR:-$G4/g4b_runsB}; export OLEANS_DIR=${OLEANS_DIR:-$G4/oleans}
ST=${STORED_TSV:-$G4/REBUILD_STORED_CANDIDATES.tsv}; W=${WORK:-/home/user/work}
[ -s "$REBUILD_DIR/SWEEP_QUEUE.tsv" ] || { echo "no $REBUILD_DIR/SWEEP_QUEUE.tsv"; exit 6; }
[ -s "$ST" ] || { echo "no stored-cell list $ST"; exit 6; }
mkdir -p "$RUNS/claims"
# this box's queue: the sweep's rows for the listed batches, in list order
python3 -I - "$REBUILD_DIR/SWEEP_QUEUE.tsv" "$LIST" "$RUNS/SWEEP_QUEUE.tsv.new" <<'EOF' || exit 6
import sys
q = {}
for l in open(sys.argv[1]):
    if l.startswith('#') or not l.strip(): continue
    q[int(l.split('\t')[0])] = l
want = [int(l.split()[0]) for l in open(sys.argv[2]) if l.strip() and not l.startswith('#')]
miss = [n for n in want if n not in q]
if miss: sys.exit('LIST batches not in the sweep queue: %s' % miss)
if len(set(want)) != len(want): sys.exit('LIST repeats a batch')
open(sys.argv[3], 'w').write('# rebuild queue from %s\n' % sys.argv[2] + ''.join(q[n] for n in want))
print('queue: %d batches' % len(want))
EOF
mv "$RUNS/SWEEP_QUEUE.tsv.new" "$RUNS/SWEEP_QUEUE.tsv"
# prints the DIFFERS cells of a failed rebuild check as <cid>:S (an eval/small-form PASS at tier 1 or 2: rerun
# stored) or <cid>:O (a stored-form tier-3 PASS: rerun with the tier-3 arguments of before 2225ebc89d, OLDT3_CELLS)
# or <cid>:T (a stored tier-1 PASS of a cell already rerun stored, argv 3: rerun in the eval form skipping tier 1,
# TIER2_CELLS; 12-30, batch 062: the sweep built e184_c0/e188_c0 at tier 2); exit 1 if any DIFFERS cell is none of these
stored_diffs() { python3 -I - "$@" <<'EOF'
import sys, re, os
if not os.path.exists(sys.argv[1]): sys.exit(1)
d = [l.split('\t')[0] for l in open(sys.argv[1]) if l.rstrip('\n').endswith('\tDIFFERS')]
if not d or any('CELL SETS DIFFER' in l for l in open(sys.argv[1])): sys.exit(1)
f = {}
for l in open(sys.argv[2]):
    m = re.match(r'(\S+) PASS .*tier=([123]) form=(eval|small|stored) ', l)
    rs = ' %s ' % (sys.argv[3] if len(sys.argv) > 3 else '')
    if m and m.group(2) in '12' and m.group(3) != 'stored': f[m.group(1)] = 'S'
    elif m and m.group(2) == '1' and m.group(3) == 'stored' and (' %s_%s ' % (sys.argv[4], m.group(1))) in rs: f[m.group(1)] = 'T'
    elif m and m.group(2) == '3' and m.group(3) == 'stored': f[m.group(1)] = 'O'
if not all(c in f for c in d): sys.exit(1)
print(' '.join('%s:%s' % (c, f[c]) for c in d))
EOF
}
# TIER2 starts from the sweep's own tier-2 PASSes (g4/REBUILD_TIER2_CANDIDATES.tsv: batch, batchname, cell, tier/form;
# 310 cells from the 278 surviving records, 12-31), so those cells take the sweep's path the first time
# deferred cells and their dump slices go to lists on this box's disk, never the sweep's shared lists (12-31)
export BIGCELL_LIST=${BIGCELL_LIST:-$W/rblists/BIGCELL.tsv} GENFAIL_LIST=${GENFAIL_LIST:-$W/rblists/GENFAIL.tsv}
BIGOUT=${BIGOUT:-$G4/bigcell/cloud-results}
# a box runs one walker, so a split cell's piece net may reach SPLIT_MAXF (12,000), as in the sweep from 12-25 21:27Z
# until 12-26 03:28Z (69735885ba then sent cells over 10,000 fields to the cloud runners, which left .done files). Pilot
# 176 (12-31): the sweep built e189/e190 (11,700 fields) split in its driver, and the rebuild deferred them at 10,000
export SPLIT_LOCAL_MAXF=${SPLIT_LOCAL_MAXF:-12000}
T2T=${TIER2_TSV:-$G4/REBUILD_TIER2_CANDIDATES.tsv}; [ -s "$T2T" ] || { echo "no tier-2 cell list $T2T"; exit 6; }
[ -s "$ST" ] || { echo "no stored-cell list $ST"; exit 6; }   # 12-31: an absent input list must stop, not read as empty
OLDT3=""; TIER2=$(awk -F'\t' '!/^#/ && $1 != "batch" && NF>=3 {printf "%s_%s ", $2, $3}' "$T2T"); STORED=$(awk -F'\t' 'NR>1 && NF>=2 {printf "%s_%s ", $1, $2}' "$ST")
grep -v '^#' "$RUNS/SWEEP_QUEUE.tsv" | while IFS=$'\t' read -r n rel sl ty br co nc fg; do
  PC=$(echo "$ty" | tr t T)_b${br}_k$co; B=${sl}_$PC; R=$RUNS/$B
  [ -f "$R/DONE" ] && continue
  # a clean stop between batches (12-31: kills at a boundary landed in a claim or a dump twice): touch RUNS/STOP.<OWNER>;
  # the walker removes it and exits 0 before claiming the next batch, so a relaunch onto a new kit or list loses nothing
  [ -f "$RUNS/STOP.$OWNER" ] && { rm -f "$RUNS/STOP.$OWNER"; echo "[$(date -u +%FT%TZ)] $OWNER: stop requested, stopping before batch $n"; exit 11; }
  # project folder entry cap (12-30: 49,914 of 50,000): wait before a batch while fewer than ENTRY_MIN_FREE (100)
  # entries are left; a batch adds about 14 entries while it runs and keeps 5 (folder, DONE, RECORDS.tgz, claim)
  # the count (find over the whole folder, ~5 min) is shared in g4/bigcell/FOLDER_ENTRIES "<entries> <epoch>": a
  # count under 20 min old is reused, else this box counts and writes it
  while :; do EF=$G4/bigcell/FOLDER_ENTRIES; read -r ne et < "$EF" 2>/dev/null
    # a count with over 2,000 entries free stays good for 2 h (a batch adds at most ~20), else 20 min (12-30: the
    # ~5 min count ran before every batch on every box)
    fr=${ENTRY_FRESH:-1200}; [ -n "${ne:-}" ] && [ $(( ${ENTRY_CAP:-50000} - ne )) -gt 2000 ] && fr=${ENTRY_FRESH_FAR:-7200}
    if [ -z "${et:-}" ] || [ $(( $(date +%s) - et )) -gt $fr ]; then ne=$(find /mnt/project-files/ 2>/dev/null | wc -l)
      [ "$ne" -gt 1000 ] && echo "$ne $(date +%s)" > "$EF.$$" && mv -f "$EF.$$" "$EF"; fi
    [ "$ne" -gt 1000 ] || { echo "[$(date -u +%FT%TZ)] $OWNER: entry count failed ($ne), waiting"; sleep 60; continue; }
    [ $(( ${ENTRY_CAP:-50000} - ne )) -ge ${ENTRY_MIN_FREE:-100} ] && break
    echo "[$(date -u +%FT%TZ)] $OWNER: project folder at $ne entries, waiting for room before batch $n"; sleep ${ENTRY_WAIT:-600}; done
  if ls "$OLEANS_DIR/$B.oleans.tgz".p[0-9][0-9] >/dev/null 2>&1 || grep -q "^$B	" "$OLEANS_DIR/MOVED.tsv" 2>/dev/null; then
    echo "[$(date -u +%FT%TZ)] batch $n $B: olean tar already shipped, not rebuilt"; continue; fi
  # cells the sweep took from the cloud big-cell runners (12-31): a cell with a g4/bigcell/cloud-results .done whose sha
  # is the sweep's done.tsv sha is not built here; it is DEFERred (DEFER_CELLS), the batch ends PARTIAL, and the close
  # (bigcell_close.sh RECLOSE=n) restores its cloud-built tar and finishes the batch (REBUILD_CHECK as ever)
  DEFER=$(for d in "$BIGOUT/${B}"_e*_c*.done; do [ -f "$d" ] || continue; c=${d##*/}; c=${c#"${B}_"}; c=${c%.done}
    [ "$(cut -d' ' -f2 "$d")" = "$(awk -v c="$c" '$1==c{v=$2} END{print v}' "$REBUILD_DIR/$B/done.tsv" 2>/dev/null)" ] && printf '%s_%s ' "$B" "$c"; done)
  [ -n "$DEFER" ] && echo "[$(date -u +%FT%TZ)] batch $n $B: $(wc -w <<< "$DEFER") cloud-built cells come from their tars"
  # this batch's rows on the box's own deferred lists go before it runs, so a restarted PARTIAL is built again here
  # (sweep.sh skips a PARTIAL batch whose missing cells are all listed) and its cells are deferred afresh
  for L in "$BIGCELL_LIST" "$GENFAIL_LIST" "$(dirname "$BIGCELL_LIST")/CLOUD4.tsv"; do [ -f "$L" ] || continue
    awk -F'\t' -v s="$sl" -v p="$PC" '!($1==s && $2==p)' "$L" > "$L.new" && mv "$L.new" "$L"; done
  for try in 1 2 3; do
    DEFER_CELLS=$DEFER STORED_CELLS=$STORED OLDT3_CELLS=$OLDT3 TIER2_CELLS=$TIER2 bash scripts/jaswal_slices/cells/sweep.sh "$OWNER" "$J" "$n" "$n"; src=$?
    if [ -n "$DEFER" ] && [ -f "$R/PARTIAL" ] && [ ! -f "$R/DONE" ]; then
      STORED_CELLS=$STORED OLDT3_CELLS=$OLDT3 TIER2_CELLS=$TIER2 RECLOSE=$n bash scripts/jaswal_slices/cells/bigcell_close.sh "$OWNER" "$J"
      [ -f "$R/DONE" ] || { nd=$(awk 'NR==FNR{if($1 !~ /^#/) d[$1]=1; next} !($1 in d){print $1}' "$R/done.tsv" "$R/cells.list" |
          while read -r c; do [ -f "$BIGOUT/${B}_$c.done" ] || printf '%s ' "$c"; done)
        echo "[$(date -u +%FT%TZ)] batch $n $B: close from the cloud tars did not end DONE (missing cells with no cloud .done: ${nd:-none}): $OWNER stops"; exit 8; }; fi
    # a DONE batch's records go into one read-back tar (pack_records.sh); a failed pack keeps the loose files and stops
    [ -f "$R/DONE" ] && { bash scripts/jaswal_slices/cells/pack_records.sh "$R" || { echo "[$(date -u +%FT%TZ)] batch $n $B: record pack failed, records kept loose: $OWNER stops"; exit 8; }; break; }
    [ $src = 3 ] || [ $src = 6 ] && { echo "[$(date -u +%FT%TZ)] $OWNER: setup check failed (rc $src)"; exit $src; }
    # a rebuild-check failure: are all DIFFERS cells eval-form tier 1/2 PASSes (the sweep's memory fallback) or
    # stored tier-3 PASSes (the sweep's tier 3 of before 2225ebc89d)?
    re=$(stored_diffs "$R/REBUILD_CHECK.tsv" "$R/cells.out" "$STORED" "$B") || { echo "[$(date -u +%FT%TZ)] batch $n $B NOT DONE (rc $src, not a form or tier-3 difference): $OWNER stops"; exit 8; }
    [ $try = 3 ] && { echo "[$(date -u +%FT%TZ)] batch $n $B still DIFFERS after the reruns ($re): $OWNER stops"; exit 8; }
    DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$sl
    for ck in $re; do c=${ck%:*}
      if [ "${ck#*:}" = T ]; then echo "[$(date -u +%FT%TZ)] batch $n $B $c: DIFFERS in the stored form too, regenerating eval at tier 2"
        STORED=$(echo " $STORED" | sed "s| ${B}_$c | |g; s|^ ||"); TIER2="$TIER2${B}_$c "
      elif [ "${ck#*:}" = O ]; then echo "[$(date -u +%FT%TZ)] batch $n $B $c: tier-3 DIFFERS, regenerating with the old tier-3 arguments"; OLDT3="$OLDT3${B}_$c "
      else echo "[$(date -u +%FT%TZ)] batch $n $B $c: DIFFERS in the eval form, regenerating stored"; STORED="$STORED${B}_$c "; fi
      # drop the eval build so neither done.tsv, the .ok nor a checkpoint restore brings it back
      awk -v c="$c" '$1 != c' "$R/done.tsv" > "$R/done.tsv.new" && mv "$R/done.tsv.new" "$R/done.tsv"
      rm -f "${W:?}/runs/$B/$c.ok" "${DP:?}/Cells/${PC}_$c.lean"
    done
    [ -f "$RUNS/claims/$n.failed" ] && mv "$RUNS/claims/$n.failed" "$RUNS/claims/$n.failed-eval-$(date -u +%H%MZ)"
  done
done; r=$?; [ $r = 11 ] && exit 0; [ $r = 0 ] || exit $r
echo "[$(date -u +%FT%TZ)] $OWNER: rebuild list walked"
