#!/bin/bash
# One helper's share of the c2820 cell rebuild. Restart-safe: rerun the same command after a restart.
# usage: ATL=<atlas-lean @ claude/project-thread-837y4h, engine B> JSD=<jaswal-sp4-data clone on YOUR branch>
#        SHARE=<share_k.txt> bash run_share_2820.sh
# 1. fetches the batch tars the share's records name (blob ids in BB7-rootb/c2820/batches/MOVED.txt; partial clone,
#    one blob at a time) into $W/bat;
# 2. restores packed outputs already on your branch (c2820/out/), then rebuilds the rest from their sha-checked sources
#    (restore_2820.py --build --list --pack);
# 3. pushes the packed outputs to c2820/out/<file>/<type>/<cid>.tgz on your branch in ~300 MB commits (read back),
#    after each cell finishes (a background loop), so a restart loses at most the cell in flight.
# Outputs of a cell are deleted from ATL's build dir only after its tar is pushed and read back (KEEP_OUTPUTS=1 keeps them).
# A refused push (e.g. a repository quota) is retried every <=15 min without end and nothing is deleted meanwhile;
# $W/PUSH_RETRYING says so. The share ends only when every pack is on the branch.
# Last line: SHARE DONE <census> or SHARE FAIL.
set -u
ATL=${ATL:?}; JSD=${JSD:?}; SHARE=${SHARE:?}
G=$(cd "$(dirname "$0")" && pwd)
R=${R2820_ROOT:-/mnt/project-files/board-1215-sidework/BB7-rootb/c2820}
W=${W:-/home/user/w/c2820share}; mkdir -p $W/bat $W/pack $W/dl
TR="

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>"
BR=$(cd $JSD && git rev-parse --abbrev-ref HEAD)
# 1
python3 -I - "$R/ledger" "$SHARE" > $W/batches.txt <<'E'
import glob, json, sys
want = set(tuple(l.split()[:3]) for l in open(sys.argv[2]) if l.strip())
b = set()
for fn in glob.glob(sys.argv[1] + '/*.jsonl'):
    for line in open(fn):
        if line.strip():
            r = json.loads(line)
            if (r['file'], r['type'], r['cid']) in want: b.add(r['batch'])
print('\n'.join(sorted(b)))
E
cd $W/dl; [ -d .git ] || { git init -q; git remote add origin ${DLURL:-$(cd $JSD && git remote get-url origin)}; }
while read b; do
  [ -s $W/bat/$b ] && continue
  read -r _ blob commit < <(grep "^$b " $R/batches/MOVED.txt) || { echo "no MOVED line for $b"; echo SHARE FAIL; exit 1; }
  for i in 1 2 3 4; do git fetch -q --filter=blob:none --depth=1 origin $commit && break; sleep $((i*15)); done
  git cat-file blob $blob > $W/bat/$b.part && mv $W/bat/$b.part $W/bat/$b || { echo "fetch fail $b"; echo SHARE FAIL; exit 1; }
done < $W/batches.txt
echo "batches $(wc -l < $W/batches.txt) fetched"
# 3 (background): push finished packs
purge() {  # $1 = a pushed tar: delete its members from the build dir (cells never import each other; the tar is on the branch)
  [ "${KEEP_OUTPUTS:-0}" = 1 ] && return 0
  tar tzf "$1" | while read m; do case "$m" in .lake/build/*)
    rm -f "$ATL/$m" "$ATL/$(echo "$m" | sed -E 's#(/[^/.]+)\.[^/]*$#\1#').setup.json";; esac; done
}
pushup() {  # push HEAD until the remote branch equals it; never gives up (a refused push keeps everything on local disk)
  local i=0
  while :; do
    git push -q origin HEAD:refs/heads/$BR 2>>$W/push_err.log && [ "$(git ls-remote origin refs/heads/$BR | cut -f1)" = "$(git rev-parse HEAD)" ] && { rm -f $W/PUSH_RETRYING; return 0; }
    i=$((i+1)); echo "push refused or not read back (try $i) $(date -u +%FT%TZ)" > $W/PUSH_RETRYING; echo "push retry $i"
    s=$((i*30)); [ $s -gt 900 ] && s=900; sleep $s
  done
}
pusher() {
  cd $JSD; pushup   # a restart may leave a local commit that never reached the branch
  while :; do
    cd $JSD; acc=0; add=(); P=$(git rev-parse HEAD)   # P: a commit the remote branch is known to hold
    for f in $(cd $W/pack && find . -name '*.tgz' | sort); do
      d=c2820/out/${f#./}; git cat-file -e $P:$d 2>/dev/null && { purge $W/pack/$f; rm -f $W/pack/$f; continue; }
      mkdir -p $(dirname $JSD/$d); cp $W/pack/$f $JSD/$d; add+=($d); acc=$((acc + $(stat -c %s $JSD/$d)))
      [ $acc -gt 300000000 ] && break
    done
    if [ ${#add[@]} -gt 0 ]; then
      git add "${add[@]}" && git commit -q -m "c2820 cell build outputs (${#add[@]} tars)$TR" || { echo COMMIT FAILED > $W/PUSH_FAILED; return 1; }
      pushup
      for d in "${add[@]}"; do purge $W/pack/${d#c2820/out/}; rm -f $W/pack/${d#c2820/out/}; done   # only after the branch holds them
      continue
    fi
    [ -e $W/BUILD_DONE ] && return 0; sleep 120
  done
}
rm -f $W/BUILD_DONE $W/PUSH_FAILED; pusher > $W/pusher.log 2>&1 & PP=$!
# 2
cd $ATL
python3 -I $G/restore_2820.py $R/ledger $W/bat --build --list $SHARE --out $JSD/c2820/out --pack $W/pack > $W/rebuild.log 2>&1; rc=$?
touch $W/BUILD_DONE; wait $PP; prc=$?
tail -1 $W/rebuild.log
[ $rc = 0 ] && [ $prc = 0 ] && [ ! -e $W/PUSH_FAILED ] && echo "SHARE DONE $(tail -1 $W/rebuild.log)" || echo SHARE FAIL
