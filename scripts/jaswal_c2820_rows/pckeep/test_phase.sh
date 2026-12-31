#!/bin/bash
# planted test of big_rerun_pk.sh R2820_PHASE=gen|build against PHASE=all, on one small real cell, isolated ROOT/WORK
set -u
K=/home/user/atlas-lean/scripts/jaswal_c2820_rows/pckeep; T=/home/user/w/pktest; ATL=/home/user/w/rb
L=$T/list.txt; echo "F28_20_m6 111 T111_000_jn_c0" > $L
mkrepo() { rm -rf $T/$1.git $T/$1; git init -q --bare $T/$1.git; git clone -q $T/$1.git $T/$1 2>/dev/null
  (cd $T/$1 && git checkout -q -b claude/project-thread-test && git -c user.email=t@t -c user.name=t commit -q --allow-empty -m init && git push -q origin HEAD 2>/dev/null; git config user.email t@t; git config user.name t); }
run() { # $1 tag  $2 phase  $3 root  $4 work  $5 res
  (cd $ATL && env ATLAS=$ATL R2820_ROOT=$3 R2820_WORK=$4 R2820_PHASE=$2 R2820_NOPURGE=1 R2820_MAXBOXES=3000000 \
     bash $K/big_rerun_pk.sh $L $5 > $T/$1.log 2>&1); echo "$1 rc=$? $(grep -E 'GEN-OK|REUSE-GEN|does not match|OK [0-9]+ s|FAIL|ALLDONE' $T/$1.log | cut -c1-90 | tr '\n' '|')"; }
rm -rf $T/rootA $T/workA $T/rootB $T/workB; mkrepo resA; mkrepo resB
# reference: one pass, as before
run ref all $T/rootA $T/workA $T/resA
# split: gen, gen again (must not search), build (must reuse)
run gen1 gen $T/rootB $T/workB $T/resB
ls $T/rootB/ledger/*.jsonl 2>/dev/null | wc -l | sed 's/^/ledger files after gen: /'
s=$(date +%s); run gen2 gen $T/rootB $T/workB $T/resB; echo "gen2 took $(( $(date +%s)-s ))s"
run build build $T/rootB $T/workB $T/resB
python3 -I - $T/rootA $T/rootB <<'P'
import glob, json, sys
def rec(r):
    x=[json.loads(l) for f in glob.glob(r+'/ledger/*.jsonl') for l in open(f) if l.strip()]
    assert len(x)==1, (r, len(x)); return x[0]
a, b = rec(sys.argv[1]), rec(sys.argv[2])
print('module sha sets equal:', a['sha'] == b['sha'], len(a['sha']), 'modules; stats equal:', a['stats'] == b['stats'])
sys.exit(0 if a['sha'] == b['sha'] and a['stats'] == b['stats'] else 1)
P
echo "compare rc=$?"
