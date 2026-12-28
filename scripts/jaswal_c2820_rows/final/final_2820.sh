#!/bin/bash
# c2820 final run, start to end: gather every cell's packed outputs, fetch every batch tar, then assemble_c2820.sh
# (census vs the 12 cut tables, restore, the 12 Rows builds, axiom audit, sorry plant). Restart-safe: rerun it.
# usage: ATL=<atlas-lean at claude/project-thread-837y4h or a descendant, engine B> JSD=<jaswal-sp4-data clone>
#        W=<work dir> [LOCAL=<dir of PC-local packs, LOCAL/<file>/<type>/<cid>.tgz (pack_local.sh)>] bash final_2820.sh
#   R2820_ROOT: the c2820 root (ledger/, batches/MOVED.txt); default the project folder.
#   BRANCHES: jaswal-sp4-data branches holding c2820/out (default below, claude/project-thread- prefixed unless pc-*).
#   OVERFLOW: 'name=url ...' other repos holding packs; their branches go in BRANCHES as name:branch.
#   STOP=assemble: stop before assemble_c2820.sh (for the planted tests).
# Steps (each must pass, else FINAL FAIL <step>; the last line is FINAL PASS <Rows sha256 digest> or FINAL FAIL):
#   L. the ledger: no duplicate key, and the LOCAL pack set is a subset of it (sets, never sizes).
#   G. gather_2820.py over LED minus LOCAL (a ledger copy in W/led_remote) with --keep LOCAL: GATHER PASS line
#      required, and its exit code.
#   M. LOCAL packs copied into W/out (each must open as a gzip tar; a key already gathered is an error), then
#      census: the set of W/out/<file>/<type>/<cid>.tgz keys equals the ledger key set.
#   B. fetch_batches.sh: every record's batch tar in W/bat (BATCHES OK line required).
#   A. assemble_c2820.sh with LED=ledger BAT=W/bat OUT=W/out: its last line must be PASS.
set -u
ATL=${ATL:?}; JSD=${JSD:?}; W=${W:?}; LOCAL=${LOCAL:-}
H=$(cd "$(dirname "$0")" && pwd); G=$(dirname $H)
R=${R2820_ROOT:-/mnt/project-files/board-1215-sidework/BB7-rootb/c2820}; LED=$R/ledger
BRANCHES=${BRANCHES:-"837y4h x78xs6 9703wc xrdmyh 73y8fc cspgu2 sgoqlv cvsse3 3l9asu b79ewx xoblxi kg25kq pc-results-c2820pc2 pc-results-c2820mmm"}
BR=""; for b in $BRANCHES; do case $b in *:*|pc-*|*/*) BR="$BR $b";; *) BR="$BR claude/project-thread-$b";; esac; done
# OVERFLOW="name=url ...": overflow repos (jaswal-sp4-data near its quota) added as remotes of JSD; name their branches
# in BRANCHES as name:branch. Batch tars stay in jaswal-sp4-data (MOVED.txt names its commits).
for o in ${OVERFLOW:-}; do n=${o%%=*}; u=${o#*=}
  git -C $JSD remote get-url $n >/dev/null 2>&1 && git -C $JSD remote set-url $n $u || git -C $JSD remote add $n $u; done
mkdir -p $W; LOG=$W/final.log
fail() { echo "FINAL FAIL $1" | tee -a $LOG; exit 1; }
echo "FINAL start $(date -u +%FT%TZ) branches:$BR" | tee $LOG
# L
python3 -I - "$LED" "$LOCAL" "$W" <<'P' >> $LOG 2>&1 || fail ledger
import glob, json, os, sys
led, loc, w = sys.argv[1:4]
keys, recs = set(), []
for fn in sorted(glob.glob(led + '/*.jsonl')):
    for line in open(fn):
        if line.strip():
            r = json.loads(line); k = (r['file'], r['type'], r['cid'])
            assert k not in keys, ('duplicate ledger record', k); keys.add(k); recs.append((k, line.rstrip('\n')))
lk = set()
if loc:
    for F in os.listdir(loc):
        if not F.startswith('F28_20_'): continue
        for T in os.listdir(loc + '/' + F):
            for c in os.listdir('%s/%s/%s' % (loc, F, T)):
                if c.endswith('.tgz'): lk.add((F, T, c[:-4]))
assert lk <= keys, ('LOCAL packs not in the ledger', sorted(lk - keys)[:10])
os.makedirs(w + '/led_remote', exist_ok=True)
with open(w + '/led_remote/remote.jsonl.part', 'w') as f:
    for k, l in recs:
        if k not in lk: f.write(l + '\n')
os.replace(w + '/led_remote/remote.jsonl.part', w + '/led_remote/remote.jsonl')
with open(w + '/local_keys.txt', 'w') as f:
    for k in sorted(lk): f.write(' '.join(k) + '\n')
print('LEDGER records', len(keys), 'local', len(lk), 'remote', len(keys) - len(lk))
P
tail -1 $LOG
# G
python3 -I $G/gather_2820.py $W/led_remote $JSD $W/out $BR --keep $W/local_keys.txt > $W/gather.log 2>&1; rc=$?
tail -3 $W/gather.log | tee -a $LOG
[ $rc = 0 ] && tail -1 $W/gather.log | grep -q '^GATHER PASS' || fail gather
# M
python3 -I - "$LED" "$LOCAL" "$W" <<'P' >> $LOG 2>&1 || fail merge
import glob, json, os, shutil, sys, tarfile
led, loc, w = sys.argv[1:4]
keys = set()
for fn in glob.glob(led + '/*.jsonl'):
    for line in open(fn):
        if line.strip(): r = json.loads(line); keys.add((r['file'], r['type'], r['cid']))
for k in [tuple(l.split()) for l in open(w + '/local_keys.txt') if l.strip()]:
    src, dst = '%s/%s/%s/%s.tgz' % ((loc,) + k), '%s/out/%s/%s/%s.tgz' % ((w,) + k)
    with tarfile.open(src, 'r:gz') as tf: assert tf.getmembers(), ('empty local pack', k)
    if os.path.exists(dst):
        assert open(src, 'rb').read() == open(dst, 'rb').read(), ('local pack differs from the one in out', k)
        continue   # a rerun
    os.makedirs(os.path.dirname(dst), exist_ok=True); shutil.copyfile(src, dst + '.part'); os.replace(dst + '.part', dst)
have = set()
for p in glob.glob(w + '/out/*/*/*.tgz'):
    c, T, F = p[:-4].split('/')[-1], p.split('/')[-2], p.split('/')[-3]; have.add((F, T, c))
print('OUT census ledger', len(keys), 'packs', len(have), 'missing', sorted(keys - have)[:10], 'extra', sorted(have - keys)[:10])
sys.exit(0 if have == keys else 1)
P
tail -1 $LOG
# B
bash $H/fetch_batches.sh $LED $JSD $W/bat > $W/batches.log 2>&1
tail -1 $W/batches.log | tee -a $LOG | grep -q '^BATCHES OK' || fail batches
[ "${STOP:-}" = assemble ] && { echo "FINAL STOPPED before assemble (STOP=assemble)" | tee -a $LOG; exit 0; }
# A
LOG=$W/assemble.log ATL=$ATL LED=$LED BAT=$W/bat OUT=$W/out bash $G/assemble_c2820.sh > $W/assemble.out 2>&1
tail -15 $W/assemble.log >> $LOG
last=$(tail -1 $W/assemble.log)
[ "$last" = PASS ] || fail "assemble ($last)"
echo "FINAL PASS rows-sha $(grep -E '^[0-9a-f]{64} ' $W/assemble.log | sort | sha256sum | cut -c1-16)" | tee -a $LOG
