#!/bin/bash
# planted test of pckeep/build_par.sh on a real finished cell (m8 000 T000_00h_jn_c0: _D + 14 _T modules), in /home/user/w/rb
set -u
K=/home/user/atlas-lean/scripts/jaswal_c2820_rows/pckeep; ATL=/home/user/w/rb; T=/home/user/w/bptest
B=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cells; P=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/RootB/Cells/F28_20_m8
C=K000_00h_jn_c0; MODS="$B.F28_20_m8.${C}_D $(for i in $(seq 0 13); do echo -n "$B.F28_20_m8.${C}_T$i "; done)"
export ATLAS=$ATL R2820_GEN=$ATL/scripts/jaswal_rootb_cut R2820_MEMBUDGET=15
# sources must equal the ledger record
python3 -I - $ATL/$P <<'P' || { echo "TEST FAIL sources differ from the ledger"; exit 1; }
import glob, hashlib, json, sys
for fn in glob.glob('/mnt/project-files/board-1215-sidework/BB7-rootb/c2820/ledger/*.jsonl'):
    for l in open(fn):
        if '"T000_00h_jn_c0"' in l and 'F28_20_m8' in l:
            r = json.loads(l)
bad = [n for n in r['sha'] if '_D' in n or '_T' in n if hashlib.sha256(open(sys.argv[1] + '/' + n, 'rb').read()).hexdigest() != r['sha'][n]]
print('sources checked', len([n for n in r['sha'] if '_D' in n or '_T' in n]), 'bad', bad); sys.exit(1 if bad else 0)
P
outs() { (cd $ATL/.lake/build && for m in ${C}_D $(for i in $(seq 0 13); do echo ${C}_T$i; done); do sha256sum lib/lean/$P/$m.olean ir/$P/$m.c 2>/dev/null; done) | sort -k2; }
rmT() { for i in "$@"; do rm -f $ATL/.lake/build/lib/lean/$P/${C}_T$i.* $ATL/.lake/build/ir/$P/${C}_T$i.*; done; }
if [ ! -s $T/seq.sha ]; then  # the one-at-a-time reference (kept from an earlier run when present)
s=$(date +%s); R2820_TPAR=1 bash $K/build_par.sh $MODS > $T/seq.out 2>&1; echo "seq rc=$? $(( $(date +%s)-s ))s lines=$(grep -c ' rc=0 ' $T/seq.out)"
outs > $T/seq.sha; echo "seq outputs $(wc -l < $T/seq.sha)"
fi
rmT $(seq 0 13)
s=$(date +%s); R2820_TPAR=${NPAR:-2} bash $K/build_par.sh $MODS > $T/par.out 2>&1; echo "par rc=$? $(( $(date +%s)-s ))s lines=$(grep -c ' rc=0 ' $T/par.out) $(tail -1 $T/par.out)"
outs > $T/par.sha; cmp -s $T/seq.sha $T/par.sha && echo "outputs identical (sha256 of 15 .olean + 15 .c)" || { echo "OUTPUTS DIFFER"; diff $T/seq.sha $T/par.sha | head; }
s=$(date +%s); R2820_TPAR=${NPAR:-2} bash $K/build_par.sh $MODS > $T/rerun.out 2>&1; echo "rerun rc=$? $(( $(date +%s)-s ))s $(tail -1 $T/rerun.out)"
# plant: a broken _T5 (its outputs removed, one line appended that does not elaborate)
f=$ATL/$P/${C}_T5.lean; cp $f $T/T5.keep; echo 'example : (1 : Nat) = 2 := rfl' >> $f; rmT 5
R2820_TPAR=${NPAR:-2} bash $K/build_par.sh $MODS > $T/plant.out 2>&1; prc=$?
echo "plant rc=$prc; rc!=0 lines: $(grep -c ' rc=[1-9]' $T/plant.out); error lines: $(grep -c error $T/plant.out)"
cp $T/T5.keep $f; R2820_TPAR=1 bash $K/build_par.sh $B.F28_20_m8.${C}_T5 > $T/fix.out 2>&1; outs | cmp -s - $T/seq.sha && echo "restored: outputs equal seq again"
