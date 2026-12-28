#!/bin/bash
# Fetch the batch tars that a set of c2820 ledger records name, by the blob ids in <R>/batches/MOVED.txt (partial
# clone, one commit at a time). Restart-safe (a finished tar is kept). usage: fetch_batches.sh LED JSD BAT [LIST]
#   LED: ledger dir (*.jsonl); JSD: a jaswal-sp4-data clone (only its origin URL is used); BAT: output dir;
#   LIST (optional): lines '<file> <type> <cid>': only these cells' batches (default: every record's).
# MOVED: ${MOVED:-${R2820_ROOT:-/mnt/project-files/board-1215-sidework/BB7-rootb/c2820}/batches/MOVED.txt}.
# Each tar is checked to open as a tar. Last line: BATCHES OK <n> or BATCHES FAIL <why>; exit 1 on FAIL.
set -u
LED=$1; JSD=$2; BAT=$3; LIST=${4:-}
MOVED=${MOVED:-${R2820_ROOT:-/mnt/project-files/board-1215-sidework/BB7-rootb/c2820}/batches/MOVED.txt}
mkdir -p $BAT/.dl
python3 -I - "$LED" "$LIST" > $BAT/.want <<'P' || { echo "BATCHES FAIL ledger"; exit 1; }
import glob, json, sys
want = set(tuple(l.split()[:3]) for l in open(sys.argv[2]) if l.strip()) if sys.argv[2] else None
b, seen = set(), set()
for fn in glob.glob(sys.argv[1] + '/*.jsonl'):
    for line in open(fn):
        if line.strip():
            r = json.loads(line); k = (r['file'], r['type'], r['cid'])
            if want is None or k in want: b.add(r['batch']); seen.add(k)
assert want is None or seen == want, ('cells not in the ledger', sorted(want - seen)[:10])
print('\n'.join(sorted(b)))
P
cd $BAT/.dl; [ -d .git ] || { git init -q; git remote add origin ${DLURL:-$(cd $JSD && git remote get-url origin)}; }
n=0
while read b; do
  [ -z "$b" ] && continue; n=$((n+1))
  [ -s $BAT/$b ] && continue
  read -r _ blob commit < <(grep "^$b " $MOVED) || { echo "BATCHES FAIL no MOVED line for $b"; exit 1; }
  for i in 1 2 3 4; do git fetch -q --filter=blob:none --depth=1 origin $commit && break; sleep $((i*15)); done
  git cat-file blob $blob > $BAT/$b.part && tar tf $BAT/$b.part > /dev/null && mv $BAT/$b.part $BAT/$b \
    || { rm -f $BAT/$b.part; echo "BATCHES FAIL fetch $b"; exit 1; }
done < $BAT/.want
echo "BATCHES OK $n"
