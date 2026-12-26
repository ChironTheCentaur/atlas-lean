#!/bin/bash
# gate_F28_24_6.sh CERT_JSON : checks of the closed file F28_24_6 on the committed bytes. Every check has a plant that must go red.
set -u; M=F28_24_6; CERT=$1; cd "$(git rev-parse --show-toplevel)"; export PATH=$HOME/.elan/bin:$PATH
B=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs; P=${B//\//.}; T=$(mktemp -d); n=0; bad=0
rep(){ n=$((n+1)); if [ "$2" = "$3" ]; then echo "PASS $1"; else echo "FAIL $1 (got $2, want $3)"; bad=$((bad+1)); fi; }
echo "HEAD $(git rev-parse HEAD)"; echo "BASE $(git merge-base HEAD a2df5d1e73)"
# 1. the olean of the closed module and of everything under it is current for the bytes on disk, and those are the committed ones
rep "work tree equals HEAD" "$(git status --porcelain -- MathlibExt | wc -l)" 0
lake build --no-build $P.T2b.Closed.$M >$T/nb 2>&1; rep "closed module up to date" $? 0
F=$B/T2b/Triples/$M/Tab.lean; cp -p $F $T/keep; echo "-- plant" >> $F
lake build --no-build $P.T2b.Closed.$M >/dev/null 2>&1; r=$?; cp -p $T/keep $F
rep "  plant: an edited table is noticed" $([ $r -ne 0 ] && echo red || echo green) red
rep "  plant undone" "$(git status --porcelain -- MathlibExt | wc -l)" 0
# 2. axioms, exact set
ax(){ grep -o "'[^']*' depends on axioms: \[[^]]*\]\|'[^']*' does not depend.*" $1 | sed "s/'[^']*' depends on axioms: //" | sort -u; }
N=D4Packing.CasePairs.T2b
{ echo "import $P.T2b.Closed.$M"; for t in chordCert_$M marked_$M triples_$M Triples.$M.T000.bound Triples.$M.T001.bound Triples.$M.T011.bound Triples.$M.T111.bound; do echo "#print axioms $N.$t"; done; } > $T/ax.lean
lake env lean $T/ax.lean > $T/ax.txt 2>&1; tr -d '\n' < $T/ax.txt | sed "s/\]/]\n/g; s/,  */, /g" > $T/ax1
rep "axioms: seven theorems reported" "$(grep -c 'depends on axioms' $T/ax1)" 7
rep "axioms: only the standard three" "$(ax $T/ax1)" "[propext, Classical.choice, Quot.sound]"
{ echo "import $P.T2b.Closed.$M"; echo "theorem planted : $N.Triples_$M := by sorry"; echo "#print axioms planted"; } > $T/pl.lean
lake env lean $T/pl.lean 2>&1 | tr -d '\n' | sed "s/\]/]\n/g" > $T/pl1; rep "  plant: sorry shows as sorryAx and is not the standard set" "$(ax $T/pl1 | grep -c sorryAx)" 1
# 3. the field that uses it (Side2824.cert2824F_of, H5) accepts the theorem as it stands
{ echo "import $P.T2b.Closed.$M"; echo "open D4Packing.CasePairs"; echo "example : True := by have h := D4Packing.CasePairsData.Side2824.cert2824F_of (H5 := T2b.marked_$M); trivial"; } > $T/f.lean
lake env lean $T/f.lean > $T/f.txt 2>&1; rep "field H5 of cert2824F_of accepts it" $? 0
sed "s/H5/H4/" $T/f.lean > $T/f9.lean; lake env lean $T/f9.lean > $T/f9.txt 2>&1
r=$?; rep "  plant: field H4 refuses it, by type mismatch" "$r $(grep -ci "type mismatch\|has type" $T/f9.txt | sed "s/^[1-9].*/red/")" "1 red"
# 4. no shortcut words in the changed Lean files, comments removed
scan(){ python3 -I - "$@" <<'Q'
import re,sys
k=0
for p in sys.argv[1:]:
    s=open(p).read(); s=re.sub(r'/-.*?-/','',s,flags=re.S); s=re.sub(r'--.*','',s)
    k+=len(re.findall(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|opaque|ofReduceBool)\b',s))
print(k)
Q
}
FS=$(git diff --name-only --diff-filter=AM a2df5d1e73 HEAD -- '*.lean'); echo "changed Lean files: $(echo "$FS" | wc -l)"
rep "no sorry, axiom, native_decide in changed files" "$(scan $FS)" 0
echo 'theorem x : 1 = 2 := by native_decide' > $T/w.lean; rep "  plant: native_decide is found" "$(scan $T/w.lean)" 1
rep "no planted cell in the tree" "$(git ls-files | grep -c 'K000_side_c2_\(leaf\|field\)')" 0
# 5. the certificate named in the file is the deposit's
S=$(sha256sum "$CERT" | cut -c1-64); rep "certificate sha in Closed" "$(grep -c "$S" $B/T2b/Closed/$M.lean)" 1
rep "certificate sha in the four type theorems" "$(grep -l "$S" $B/T2b/Triples/$M/T{000,001,011,111}.lean | wc -l)" 4
echo "$((n-bad)) of $n passed"; [ $bad = 0 ] && echo "GATE PASS" || { echo "GATE FAIL"; exit 1; }
