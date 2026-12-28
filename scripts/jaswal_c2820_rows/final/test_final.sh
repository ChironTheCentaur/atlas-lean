#!/bin/bash
# Planted tests of final_2820.sh steps L, G, M, B (STOP=assemble) on a synthetic 4-cell ledger, a local bare origin
# with two pack branches + a batch branch, and one LOCAL pack. Each red case must end FINAL FAIL <its step>.
set -u
H=$(cd "$(dirname "$0")" && pwd); T=${T:-/tmp/final2820_test}; rm -rf $T; mkdir -p $T; cd $T
git init -q --bare o.git; git clone -q o.git jsd 2>/dev/null; cd jsd; git config user.email t@t; git config user.name t
mk() { # $1 dir $2 name: a small gzip tar with one member
  mkdir -p $T/m; echo "$2" > $T/m/$2.olean; tar czf $1 -C $T/m $2.olean; }
K1="F28_20_m6 000 T000_000_jn_c0"; K2="F28_20_m6 001 T001_000_jn_c0"; K3="F28_20_m7 111 T111_000_jn_c0"; K4="F28_20_m8 011 T011_000_jn_c0"
# batch branch
git checkout -q -b batches; mkdir -p b; echo x > $T/bx; tar cf b/bat1.tar -C $T bx; git add b; git commit -qm b; git push -q origin batches 2>/dev/null
mkdir -p $T/root/ledger $T/root/batches
echo "bat1.tar $(git rev-parse HEAD:b/bat1.tar) $(git rev-parse HEAD)" > $T/root/batches/MOVED.txt
for k in "$K1" "$K2" "$K3" "$K4"; do set -- $k; echo "{\"file\":\"$1\",\"type\":\"$2\",\"cid\":\"$3\",\"batch\":\"bat1.tar\",\"sha\":{},\"build\":[]}"; done > $T/root/ledger/l.jsonl
put() { # $1 branch, rest: keys "F T C"
  local b=$1; shift; git checkout -q --orphan $b; git rm -rqf . 2>/dev/null
  for k in "$@"; do set -- $k; mkdir -p c2820/out/$1/$2; mk c2820/out/$1/$2/$3.tgz $3; done
  git add c2820; git commit -qm $b; git push -q origin $b 2>/dev/null; }
put claude/project-thread-aaa "$K1" "$K2"; put pc-results-x "$K3"
mkdir -p $T/local/F28_20_m8/011; mk $T/local/F28_20_m8/011/T011_000_jn_c0.tgz T011_000_jn_c0
run() { # $1 name $2 expected last line prefix, rest env
  local n=$1 e=$2; shift 2
  out=$(env R2820_ROOT=$T/root ATL=$T JSD=$T/jsd W=$T/w_$n LOCAL=$T/local BRANCHES="aaa pc-results-x" STOP=assemble "$@" \
        bash $H/final_2820.sh 2>&1 | tail -1)
  case "$out" in "$e"*) echo "OK   $n: $out";; *) echo "BAD  $n: expected '$e', got '$out'"; BAD=1;; esac; }
BAD=0
run green "FINAL STOPPED"
run rerun_green "FINAL STOPPED" W=$T/w_green
# missing cell: K3's branch not gathered
run missing "FINAL FAIL gather" BRANCHES=aaa
# extra cell: a LOCAL pack the ledger does not have
cp -r $T/local $T/local_x; mkdir -p $T/local_x/F28_20_m8/000; mk $T/local_x/F28_20_m8/000/T000_999_jn_c0.tgz x
run extra_local "FINAL FAIL ledger" LOCAL=$T/local_x
# missing LOCAL pack (K4 neither local nor on a branch)
mkdir -p $T/local_e; run missing_local "FINAL FAIL gather" LOCAL=$T/local_e
# corrupted branch pack
git checkout -q claude/project-thread-aaa; head -c 20 c2820/out/F28_20_m6/000/T000_000_jn_c0.tgz > z; mv z c2820/out/F28_20_m6/000/T000_000_jn_c0.tgz
git commit -qam bad; git push -q origin HEAD 2>/dev/null; git checkout -q -b claude/project-thread-good HEAD~1; git push -q origin HEAD 2>/dev/null
run corrupt_branch "FINAL FAIL gather"
run good_branch_ok "FINAL STOPPED" BRANCHES="good pc-results-x"
# corrupted LOCAL pack
cp -r $T/local $T/local_c; echo junk > $T/local_c/F28_20_m8/011/T011_000_jn_c0.tgz
run corrupt_local "FINAL FAIL merge" LOCAL=$T/local_c BRANCHES="good pc-results-x"
# duplicate ledger record
cp -r $T/root $T/root_d; head -1 $T/root/ledger/l.jsonl > $T/root_d/ledger/dup.jsonl
run dup_ledger "FINAL FAIL ledger" R2820_ROOT=$T/root_d BRANCHES="good pc-results-x"
# batch with no MOVED line
cp -r $T/root $T/root_m; : > $T/root_m/batches/MOVED.txt
run no_moved "FINAL FAIL batches" R2820_ROOT=$T/root_m BRANCHES="good pc-results-x"
# overflow repo: K3's pack only in a second repo, reached as ovf:<branch>
git init -q --bare $T/ovf.git; git clone -q $T/ovf.git $T/ovf 2>/dev/null
(cd $T/ovf && git config user.email t@t && git config user.name t && git checkout -q -b claude/x && set -- $K3 && mkdir -p c2820/out/$1/$2 && \
  { mkdir -p $T/m; echo $3 > $T/m/$3.olean; tar czf c2820/out/$1/$2/$3.tgz -C $T/m $3.olean; } && git add c2820 && git commit -qm o && git push -q origin HEAD 2>/dev/null)
run overflow_ok "FINAL STOPPED" BRANCHES="good ovf:claude/x" OVERFLOW="ovf=$T/ovf.git"
run overflow_unnamed "FINAL FAIL gather" BRANCHES="good" OVERFLOW="ovf=$T/ovf.git"
echo "TESTS $([ $BAD = 0 ] && echo PASS || echo FAIL)"
