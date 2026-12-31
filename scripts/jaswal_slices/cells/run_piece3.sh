#!/usr/bin/env bash
# One floored/bent triple piece end to end, sweep version (T2f G4b): run_piece2.sh, then a gate (full with
# plants when GATE_FULL=1, else bound + build + axioms), a DONE summary, and cleanup of the local cell files.
# usage: run_piece3.sh DEPOSIT SLICE_REL SLICE TYPE BRANCH COMBO J RUNS
# Restart-proof: run_piece2.sh skips finished steps and cells (.ok bound to the module sha); DONE marks the piece.
set -u
DEP=$1; REL=$2; SL=$3; TY=$4; BR=$5; CO=$6; J=$7; RUNS=$8
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
TU=$(echo "$TY" | tr t T); PC=${TU}_b${BR}_k${CO}; R=$RUNS/${SL}_$PC
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL
[ -f "$R/DONE" ] && { echo "$SL $PC already DONE"; exit 0; }
t0=$(date +%s)
scripts/jaswal_slices/cells/run_piece2.sh "$DEP" "$REL" "$SL" "$TY" "$BR" "$CO" "$J" "$RUNS"; rc=$?
[ $rc -eq 8 ] && { echo "$SL $PC NOT DONE: deferred-cell list write failed"; exit 8; }
if [ $rc -eq 5 ]; then   # corner cells deferred (run_piece2.sh): keep the passing cells (done list, local modules), drop the dump
  nd=$(grep -c "^[^ ]* DEFER" "$R/cells.out"); np=$(grep -c " PASS \| SKIP" "$R/cells.out")
  printf 'slice %s piece %s cells_pass %s deferred %s PARTIAL (corner cells deferred to the corner list)\n' "$SL" "$PC" "$np" "$nd" > "$R/PARTIAL"
  # each deferred cell's slice of the dump (its own rows + P/T/END, which is all gen_cellfex.py reads for it: same
  # output as the full dump, checked on S2385 T000_b0_k011 e1_c0) goes next to the corner list, then the dump goes
  GD=$(dirname "${GENFAIL_LIST:-/mnt/project-files/board-1215-sidework/BB7-T2f/g4/corner-k16/GENFAIL.tsv}")/dumps; mkdir -p "$GD"
  Dl=${WORK:-/home/user/work}/cells/${SL}_$PC.tsv; keep=0
  if [ -s "$Dl" ]; then for c in $(grep "^[^ ]* DEFER" "$R/cells.out" | cut -d' ' -f1); do o=$GD/${SL}_${PC}_$c.dump.tsv.gz
    awk -F'\t' -v c="$c" '$1=="P"||$1=="T"||$1=="END"||$1==c' "$Dl" | gzip > "$o.tmp" &&
      gunzip -c "$o.tmp" | awk -F'\t' -v c="$c" '$1==c && $2=="OK"{k=1} END{exit !k}' && mv "$o.tmp" "$o" || keep=1; done
    [ $keep = 0 ] && rm -f "$Dl"; fi
  cat "$R/PARTIAL"; exit 5; fi
v=$(grep "^VERDICT" "$R/GATE.md" 2>/dev/null | tail -1)
n=$(grep -c " PASS \| SKIP" "$R/cells.out" 2>/dev/null); nf=$(grep -vc " PASS \| SKIP" "$R/cells.out" 2>/dev/null)
cpu=$(cat "$R/cells.prev" "$R/cells.out" 2>/dev/null | grep -o "cpu=[0-9]*" | cut -d= -f2 | paste -sd+ | bc 2>/dev/null)
gen=$(cat "$R/cells.prev" "$R/cells.out" 2>/dev/null | grep -o "gen=[0-9]*" | cut -d= -f2 | paste -sd+ | bc 2>/dev/null)
if [ $rc -eq 0 ] && echo "$v" | grep -q "PASS"; then
  # the committed modules also go to the project folder, so a reclaimed container loses nothing
  cp "$DP/Cells/$PC.lean" "$R/table.lean"; cp "$DP/Pieces/$PC.lean" "$R/piece.lean"
  # the per-cell files of the piece (local, see run_piece2.sh) go to the project folder as one checked tar
  L=${WORK:-/home/user/work}/runs/${SL}_$PC
  if [ -d "$L" ]; then python3 -I scripts/jaswal_slices/cells/bundle.py "$R/cells.tgz" "$L" > "$R/bundle.log" 2>&1 || {
    echo "$SL $PC NOT DONE: bundle check failed"; exit 8; }; fi
  # read back the saved files before DONE (12-25, project folder near its cap; a refused write can look saved):
  # table/piece sha, done.tsv cell set = cells.list set; a failed save is exit 8, on which sweep.sh stops the driver
  python3 -I scripts/jaswal_slices/cells/check_saved.py "$R" "$DP/Cells/$PC.lean" "$DP/Pieces/$PC.lean" || {
    echo "$SL $PC NOT DONE: save check failed"; exit 8; }
  # OLEAN SHIPMENT (12-28, Finish thread: the slice assembly loads built oleans and does not rebuild): before DONE,
  # and before the cell build files are deleted below, every built module of the piece (slice Tab/CellTab, cell table,
  # cells and their split/chunk parts, piece) goes into one tar of .olean, .olean.server and .olean.private files plus
  # done.tsv, GATE.md, OLEAN.SHA256SUMS of those files, SOURCES.sha256 (sha256 of each module's .lean) and MANIFEST
  # (kit commit = the tree commit the modules were built in, lean --version); format agreed with the Finish thread
  # 12-28. Written to OLEANS_DIR (default RUNS/../oleans) as <slice>_<piece>.oleans.tgz.pNN parts of 90 MB (the mount
  # cuts single writes near 500 MB) + <slice>_<piece>.oleans.SHA256SUMS.parts (each part, then the whole tar); read
  # back (parts joined, sha) before DONE. A failure is exit 8.
  # OLEANS=0 skips it.
  # REBUILD_OF=<the sweep's done.tsv> (12-28, rebuild of DONE batches whose oleans were lost): every cell's sha must be
  # the sweep's, or the sweep's once the heartbeat lines of kit 78d0faf72ef are taken out of the new module (unsplit0 in
  # cells.out); the cell sets must be equal. The module is otherwise byte-identical, so its theorem names and statements
  # are the sweep's. R/REBUILD_CHECK.tsv lists every cell (old sha, new sha, unsplit0, verdict) and goes into the olean
  # tar; any other difference is NOT DONE (exit 8).
  # REBUILD_DIR=<dir> (a whole rebuild run): REBUILD_OF is <dir>/<slice>_<piece>/done.tsv; a batch with no record there stops
  [ -n "${REBUILD_DIR:-}" ] && { REBUILD_OF=$REBUILD_DIR/${SL}_$PC/done.tsv; [ -s "$REBUILD_OF" ] || { echo "$SL $PC NOT DONE: no sweep record $REBUILD_OF"; exit 8; }; }
  if [ -n "${REBUILD_OF:-}" ]; then
    python3 -I - "$REBUILD_OF" "$R/done.tsv" "$R/cells.out" "$R/REBUILD_CHECK.tsv" "$DP/Cells/${PC}_" <<'PYEOF' || { echo "$SL $PC NOT DONE: rebuild differs from the sweep record (see $R/REBUILD_CHECK.tsv)"; exit 8; }
import sys, re
def last(p):
    d = {}
    for l in open(p):
        if l.startswith('#') or not l.strip(): continue
        c, h = l.split()[:2]; d[c] = h
    return d
old, new = last(sys.argv[1]), last(sys.argv[2]); u0 = {}
for l in open(sys.argv[3]):
    m = re.match(r'(\S+) PASS .* unsplit0=([0-9a-f]{64})', l)
    if m: u0[m.group(1)] = m.group(2)
# a cell SKIPped on resume (restored from a checkpoint) prints no unsplit0 (12-29, PC rebuild: all 88 heartbeat-only
# cells of batch 013 would read DIFFERS after a restart): take it from the module in the tree, only if that module is
# the one done.tsv records (sha256 equal); the two lines are the ones build_cells.sh leaves out for unsplit0
import hashlib, os
HB = {'-- one membership case per piece: the default budget runs out near 7 pieces (batch 344, 10 pieces)', 'set_option maxHeartbeats 4000000 in'}
for c in set(new) - set(u0):
    f = sys.argv[5] + c + '.lean'
    if not os.path.isfile(f): continue
    b = open(f, 'rb').read()
    if hashlib.sha256(b).hexdigest() != new[c]: continue
    ls = b.split(b'\n'); t = ls[:-1] if ls and ls[-1] == b'' else ls
    u0[c] = hashlib.sha256(b''.join(l + b'\n' for l in t if l.decode() not in HB)).hexdigest()
# a cell built split by check (split_cell.py: the top module records each part's sha256) is compared as the split of
# the module without those lines (12-31, pilot 176 S2355 T001_b1_k010 e189_c0/c1, e190_c0/c1): the split puts the two
# lines at the end of the block before them, so each part and the top drop them plus the blank line after them where a
# blank line precedes them (the join of split_cell.py's blocks), the top's part shas are those of the stripped parts,
# and the sha of the stripped top is what a kit before 78d0faf72ef gives. Only for a top in the tree whose sha256 is the
# done.tsv one and whose every part has the sha the top records; the value goes in the unsplit0 column
C, S = '-- one membership case per piece: the default budget runs out near 7 pieces (batch 344, 10 pieces)', 'set_option maxHeartbeats 4000000 in'
def strip_split(t):
    L = t.split('\n'); o = []; i = 0
    while i < len(L):
        if L[i] == C and i + 1 < len(L) and L[i + 1] == S:
            i += 2
            if i < len(L) and L[i] == '' and o and o[-1] == '': i += 1
            continue
        o.append(L[i]); i += 1
    return '\n'.join(o)
sp = re.compile(r'^-- split part (\S+) sha256 ([0-9a-f]{64})$')
for c in new:
    f = sys.argv[5] + c + '.lean'
    if not os.path.isfile(f): continue
    b = open(f, 'rb').read()
    if hashlib.sha256(b).hexdigest() != new[c]: continue
    top = b.decode(); parts = [m.groups() for m in map(sp.match, top.split('\n')) if m]
    if not parts: continue
    ok = True
    for x, h in parts:
        pf = sys.argv[5] + c + '_' + x + '.lean'
        if not os.path.isfile(pf): ok = False; break
        pb = open(pf, 'rb').read()
        if hashlib.sha256(pb).hexdigest() != h: ok = False; break
        top = top.replace(h, hashlib.sha256(strip_split(pb.decode()).encode()).hexdigest())
    if ok: u0[c] = hashlib.sha256(strip_split(top).encode()).hexdigest()
bad = 0; out = ['cell\told\tnew\tunsplit0\tverdict']
eh = [open(x).readline().rstrip('\n') for x in sys.argv[1:3]]   # 12-31: the #engine header must match too (both sides must have one)
if not eh[0].startswith('#engine=') or eh[0] != eh[1]:
    out.append('ENGINE HEADER DIFFERS\told %s\tnew %s' % tuple(eh)); bad = 1
if set(old) != set(new):
    out.append('CELL SETS DIFFER\told-only %s\tnew-only %s' % (sorted(set(old) - set(new)), sorted(set(new) - set(old)))); bad = 1
for c in sorted(set(old) & set(new)):
    v = 'same' if old[c] == new[c] else ('heartbeat-lines-only' if u0.get(c) == old[c] else 'DIFFERS'); bad |= v == 'DIFFERS'
    out.append('\t'.join([c, old[c], new[c], u0.get(c, '-'), v]))
open(sys.argv[4], 'w').write('\n'.join(out) + '\n')
print('rebuild check: %d cells, %d same, %d heartbeat lines only, %d differ' % (len(new), sum(l.endswith('\tsame') for l in out), sum(l.endswith('only') for l in out), sum(l.endswith('DIFFERS') for l in out)))
sys.exit(bad)
PYEOF
  fi
  if [ "${OLEANS:-1}" != 0 ]; then OD=${OLEANS_DIR:-$(dirname "$RUNS")/oleans}; B=${SL}_$PC; LB=.lake/build/lib/lean
    X=$(mktemp -d "${OLEANS_TMP:-/tmp}/ol.XXXXXX"); mkdir -p "$X/s"
    ( cd "$LB" && ls $DP/Tab.olean* $DP/CellTab.olean* $DP/Cells/$PC.olean* $DP/Cells/${PC}_e*.olean* $DP/Pieces/$PC.olean* 2>/dev/null ) > "$X/l"
    for m in $DP/Tab $DP/CellTab $DP/Cells/$PC $DP/Pieces/$PC; do [ -f "$LB/$m.olean" ] || { echo "$SL $PC NOT DONE: no $m.olean to ship"; rm -rf "$X"; exit 8; }; done
    ( cd "$LB" && sha256sum $(cat "$X/l") ) > "$X/s/OLEAN.SHA256SUMS"
    kh=$(git rev-parse HEAD 2>/dev/null); lv=$(lean --version 2>/dev/null | head -1)
    [ -n "$kh" ] && [ -n "$lv" ] || { echo "$SL $PC NOT DONE: no git HEAD or lean --version for the MANIFEST"; rm -rf "$X"; exit 8; }
    printf 'batch %s\nkit %s\ntree %s\ntoolchain %s\n' "$B" "$kh" "$kh" "$lv" > "$X/s/MANIFEST"
    sed -n 's/\.olean$/.lean/p' "$X/l" | while read -r f; do [ -f "$f" ] && sha256sum "$f"; done > "$X/s/SOURCES.sha256"
    # 12-31: the generated sources ship too (main's full check builds cells from source; a hash-bound olean is not enough)
    cut -c67- "$X/s/SOURCES.sha256" > "$X/srcl"; [ "$(wc -l < "$X/srcl")" -ge 4 ] && [ "$(wc -l < "$X/srcl")" = "$(grep -c '\.olean$' "$X/l")" ] || { echo "$SL $PC NOT DONE: a module to ship has no .lean source ($(wc -l < "$X/srcl") sources, $(grep -c '\.olean$' "$X/l") oleans)"; rm -rf "$X"; exit 8; }
    cp "$R/done.tsv" "$R/GATE.md" "$X/s/" && { [ -z "${REBUILD_OF:-}" ] || cp "$R/REBUILD_CHECK.tsv" "$X/s/"; } &&
    tar czf "$X/$B.tgz" -C "$PWD" -T "$X/srcl" -C "$LB" -T "$X/l" -C "$X/s" $(cd "$X/s" && ls) &&
    [ "$(tar tzf "$X/$B.tgz" | wc -l)" = "$(( $(wc -l < "$X/srcl") + $(wc -l < "$X/l") + $(ls "$X/s" | wc -l) ))" ] &&
    mkdir "$X/v" && tar xzf "$X/$B.tgz" -C "$X/v" -T "$X/srcl" && ( cd "$X/v" && sha256sum -c --quiet "$X/s/SOURCES.sha256" ) || { echo "$SL $PC NOT DONE: olean tar failed"; rm -rf "$X"; exit 8; }
    H=$(sha256sum < "$X/$B.tgz" | cut -c1-64); mkdir -p "$OD"; rm -f "$OD/$B.oleans.tgz".p[0-9][0-9]
    split -b 90000000 -d -a 2 "$X/$B.tgz" "$OD/$B.oleans.tgz.p" &&
    [ "$(cat "$OD/$B.oleans.tgz".p[0-9][0-9] | sha256sum | cut -c1-64)" = "$H" ] &&
    { ( cd "$OD" && sha256sum "$B.oleans.tgz".p[0-9][0-9] ); echo "$H  $B.oleans.tgz"; } > "$OD/$B.oleans.SHA256SUMS.parts" &&
    ( cd "$OD" && head -n -1 "$B.oleans.SHA256SUMS.parts" | sha256sum -c --quiet ) && [ "$(tail -1 "$OD/$B.oleans.SHA256SUMS.parts" | cut -c1-64)" = "$H" ] || { echo "$SL $PC NOT DONE: olean tar did not read back from $OD"; rm -rf "$X"; exit 8; }
    echo "$SL $PC oleans shipped: $OD/$B.oleans.tgz ($(wc -l < "$X/l") files, $(stat -c %s "$X/$B.tgz") bytes)"; rm -rf "$X"; fi
  printf 'slice %s piece %s cells_pass %s cpu_s %s gen_s %s wall_s %s %s\n' "$SL" "$PC" "$n" "${cpu:-0}" "${gen:-0}" "$(( $(date +%s) - t0 ))" "$v" > "$R/DONE"
  grep -q "^slice $SL piece $PC cells_pass $n " "$R/DONE" 2>/dev/null || { echo "$SL $PC NOT DONE: DONE did not read back"; rm -f "$R/DONE"; exit 8; }
  [ -d "$R/ckpt" ] && bash scripts/jaswal_slices/cells/ckpt_cells.sh drop "$R" "$ROOT" "$SL" "$PC"   # build checkpoint: not needed once DONE
  # keep the table and piece modules (committed) and the sha manifest (R/done.tsv, and the .ok files in R/cells.tgz); cell modules regenerate
  # byte for byte from the dump, so the local copies and build outputs go
  # find, not a glob (12-28, l223 batch 398: ~13,400 paths passed the argument limit, rm failed silently, 4.8 GB stayed)
  find "$DP/Cells" -maxdepth 1 -type f -name "${PC}_e*.lean" -delete 2>/dev/null
  for d in .lake/build/lib/lean/$DP/Cells .lake/build/ir/$DP/Cells; do [ -d "$d" ] && find "$d" -maxdepth 1 -type f -name "${PC}_e*.*" -delete; done
  rm -f "${WORK:-/home/user/work}/cells/${SL}_$PC.tsv"
  [ -d "$L" ] && rm -rf "$L"
  cat "$R/DONE"
else
  echo "$SL $PC NOT DONE rc=$rc failing_cells=$nf $v"; exit 1
fi
