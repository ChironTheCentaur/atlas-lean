#!/bin/bash
# Planted test of gen_fexcut_par.py (GEN_PAR parallel box search) against the 28-20 generator it patches.
#   test_gen_par.sh GEN DUMP.tsv.gz CID F T [GARGS...]
# GEN = the generator dir the PC uses (R2820_GEN, holding the original gen_fexcut.py). Runs the original, the patch
# with GEN_PAR=1 and with GEN_PAR=${PAR:-4}, and a planted patch (subtrees put back one place off); PASS needs the
# three real outputs byte-identical with equal stats, and the plant's output different. Last line: PASS or FAIL.
set -u
G=$1; D=$2; C=$3; F=$4; T=$5; shift 5; GA=${*:-"--Bp 64 --Br 48 --egroup 1.2e8"}
H=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
B=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cells
m=$(sed -E 's/^T([0-9]{3})_([0hm]{3})_j(n|[0-9]+)_c([0-9]+)$/\2 \3 \4/' <<<"$C"); read -r Fs Js k <<<"$m"
J=$([ "$Js" = n ] && echo '∅' || echo "{$(sed 's/./&, /g; s/, $//' <<<"$Js")}")
FF=$(fold -w1 <<<"$Fs" | awk '{printf "%s%s", (NR>1?", ":""), ($1=="0"?"some false":$1=="h"?"some true":"none")}')
TI=$(case $T in 000) echo 0;; 001) echo 1;; 011) echo 2;; 111) echo 3;; esac)
for v in orig patch plant; do mkdir -p $W/$v; cp $G/*.py $W/$v/; done
cp $H/gen_fexcut_par.py $W/patch/gen_fexcut.py; cp $H/gen_fexcut_par.py $W/plant/gen_fexcut.py
sed -i 's/return res\[u\[1\]\]\[0\]/return res[(u[1] + 1) % len(res)][0]/' $W/plant/gen_fexcut.py
grep -q '(u\[1\] + 1)' $W/plant/gen_fexcut.py || { echo "plant not applied"; echo FAIL; exit 1; }
run() { local dir=$1 out=$2; shift 2; env "$@" python3 -I $W/$dir/gen_fexcut.py "$D" "$C" "$out" --mod $B.$F.K${C#T} --data $F \
  --cells $B.$F.Cut.L$T --cellns D4Packing.CasePairs.RootB.Cells.$F.L$T --cellname c${Fs}_j${Js}_$k --chartJ "$J" \
  --chartF "![$FF]" --tidx $TI --stats $out.json $GA > $out.log 2>&1; echo $?; }
t0=$(date +%s); r1=$(run orig $W/o.lean GEN_PAR=1); t1=$(date +%s)
r2=$(run patch $W/p1.lean GEN_PAR=1)
t2=$(date +%s); r3=$(run patch $W/pn.lean GEN_PAR=${PAR:-4}); t3=$(date +%s)
r4=$(run plant $W/pl.lean GEN_PAR=${PAR:-4})
# checkpoint (GEN_PAR_CKPT): a fresh run, a full-reuse rerun and a rerun after one saved subtree's path is planted
# wrong must all equal the original, and the planted file must not be reused.
r5=$(run patch $W/c1.lean GEN_PAR=${PAR:-4} GEN_PAR_CKPT=$W/ck); r6=$(run patch $W/c2.lean GEN_PAR=${PAR:-4} GEN_PAR_CKPT=$W/ck)
n=$(ls $W/ck/*.json | wc -l); u2=$(grep -oP 'GEN_PAR_CKPT reused \K[0-9]+' $W/c2.lean.log)
python3 -c "import json,sys;f=sys.argv[1];d=json.load(open(f));d['path'][0][1]^=1;json.dump(d,open(f,'w'))" $W/ck/0.json
r7=$(run patch $W/c3.lean GEN_PAR=${PAR:-4} GEN_PAR_CKPT=$W/ck); u3=$(grep -oP 'GEN_PAR_CKPT reused \K[0-9]+' $W/c3.lean.log)
echo "ckpt rc=$r5$r6$r7 files=$n reused rerun=$u2 after-plant=$u3"
echo "rc orig=$r1 par1=$r2 par${PAR:-4}=$r3 plant=$r4; seconds orig=$((t1-t0)) par${PAR:-4}=$((t3-t2))"
st() { python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['stats'])" $1.json; }
for f in o p1 pn pl; do [ -f $W/$f.lean ] && echo "$f $(sha256sum < $W/$f.lean | cut -c1-16) $(st $W/$f.lean)"; done
ok=1; [ "$r1$r2$r3" = 000 ] || ok=0
cmp -s $W/o.lean $W/p1.lean && cmp -s $W/o.lean $W/pn.lean || ok=0
[ "$(st $W/o.lean)" = "$(st $W/pn.lean)" ] || ok=0
cmp -s $W/o.lean $W/pl.lean && { echo "plant not caught"; ok=0; }
[ "$r5$r6$r7" = 000 ] || ok=0
for c in c1 c2 c3; do cmp -s $W/o.lean $W/$c.lean || { echo "ckpt $c differs"; ok=0; }; done
[ "$u2" = "$n" ] && [ "$u3" = $((n - 1)) ] || { echo "ckpt reuse wrong"; ok=0; }
# EXPECT=<sha prefix>: the original's output must start with it (e.g. the ledger out_sha), so a mangled argument shows.
[ -n "${EXPECT:-}" ] && { sha256sum < $W/o.lean | grep -q "^$EXPECT" || { echo "orig sha is not EXPECT=$EXPECT"; ok=0; }; }
[ $ok = 1 ] && echo PASS || echo FAIL
