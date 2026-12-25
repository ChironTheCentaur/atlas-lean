#!/bin/bash
# Gate for the step from cut cells to a file's theorem: Ladder/CutAssembly.lean, CutAssemblyB.lean, CutAssemblyK.lean, wire_cut.py.
# Usage (atlas-lean root, elan on PATH): gate_cut.sh OUT
#   1. statements: for the eight files N21 m5-m7, N22 m3-m5, N23 m3, m4 every row builds with all its cells as hypotheses, and the file's
#      `Cert.Triples` with its four rows as hypotheses (no cell module is needed); standard axioms only
#   2. plants, each must fail for its reason: two cells swapped, a cell left out, a row's bound one unit off, two rows of the
#      file swapped, a mark box changed, a ceiling moved, a cell id that is not in the table; the unchanged copies must build
# Writes git-ignored files (Ladder/Cut/F*/Row*.lean, Tri.lean, Plant/): run it before the real rows are generated.
set -u
exec > >(tee "$1") 2>&1
PK=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder; D=${PK//.//}; W=scripts/jaswal_ladder/wire/wire_cut.py
T=$(mktemp -d); fail=0; : > $T/none; FS="F21_5 F21_6 F21_7 F22_3 F22_4 F22_5 F23_3 F23_4"
echo "head $(git rev-parse HEAD)  dirty $(git status --porcelain | wc -l)  date $(date -u +%FT%TZ)"
sha256sum $D/CutAssembly.lean $D/CutAssemblyB.lean $D/CutAssemblyK.lean $W
echo "== 1. statements"
M=; for f in $FS; do for t in 000 001 011 111; do python3 -I $W row $f $t $T/none || fail=1; M="$M $PK.Cut.$f.Row$t"; done
  python3 -I $W file $f 000 001 011 111 || fail=1; M="$M $PK.Cut.$f.Tri"; done
lake build $M > $T/b.log 2>&1; rc=$?; echo "BUILD_RC=$rc"; [ $rc -eq 0 ] || { grep -m5 '^error' $T/b.log; fail=1; }
N=D4Packing.CasePairs.Ladder; { for m in $M; do echo "import $m"; done
  for f in $FS; do for t in 000 001 011 111; do echo "#print axioms $N.Cut.$f.Row$t.row"; done; echo "#print axioms $N.Cut.$f.Tri.triples"; done; } > $T/ax.lean
lake env lean $T/ax.lean 2>&1 | python3 -I -c 'import re, sys; print(re.sub(r"\n\s+", " ", sys.stdin.read()), end="")' > $T/ax.out
STD='(propext|Classical\.choice|Quot\.sound)'; want=$(grep -c '^#print' $T/ax.lean)
n=$(grep -cE "depends on axioms: \[$STD(, $STD)*\]$" $T/ax.out); echo "AXIOMS std=$n, want $want"; [ "$n" -eq "$want" ] || { head -5 $T/ax.out; fail=1; }
echo "== 2. plants"
plant() { # NAME SOURCE OLD NEW (regex, once); OLD empty = unchanged control
  local pd=$D/Cut/F21_5/Plant; mkdir -p $pd
  python3 -I - "$D/Cut/$2.lean" "$pd/$1.lean" "$3" "$4" "$1" <<'EOF' || { echo "PLANT_BROKEN $1"; fail=1; return 9; }
import re, sys
s = open(sys.argv[1]).read(); old, new, name = sys.argv[3:6]
if old:
    t = re.sub(old, new, s, count=1, flags=re.S)
    assert t != s, old
    s = t
ns = re.search(r'^namespace (\S+)$', s, re.M).group(1)
s = s.replace('namespace %s\n' % ns, 'namespace %s.Plant%s\n' % (ns, name)).replace('end %s\n' % ns, 'end %s.Plant%s\n' % (ns, name))
open(sys.argv[2], 'w').write(s)
EOF
  lake build $PK.Cut.F21_5.Plant.$1 > $T/$1.log 2>&1; }
red() { plant "$@"; local rc=$?; if [ $rc -ne 0 ] && grep -q "^error: MathlibExt.*Plant/$1.lean" $T/$1.log; then echo "PLANT_RED $1 ($(grep -m1 "^error: MathlibExt" $T/$1.log | sed 's|.*/||' | cut -c1-110))"; else echo "PLANT_GREEN $1 rc=$rc"; fail=1; fi; }
green() { if plant "$1" "$2" '' ''; then echo "CONTROL_GREEN $1"; else echo "CONTROL_RED $1"; fail=1; fi; }
green rowok F21_5/Row000; green rowbok F22_5/Row000; green triok F21_5/Tri; green rowkok F23_3/Row000; green trikok F23_3/Tri
red cellswap F21_5/Row000 'exact ⟨hc000_jn_0, hc00h_jn_0,' 'exact ⟨hc00h_jn_0, hc000_jn_0,'
red cellmissing F21_5/Row000 'exact ⟨hc000_jn_0, ' 'exact ⟨'
red cellswapb F22_5/Row000 'exact ⟨hc000_jn_0, hc00h_jn_0,' 'exact ⟨hc00h_jn_0, hc000_jn_0,'
red cellswapk F23_3/Row000 'exact ⟨hc000_jn_0, hc00h_jn_0,' 'exact ⟨hc00h_jn_0, hc000_jn_0,'
red ceiling F23_3/Row000 'Tab.bQ Tab.wQ Tab.kapQ' 'Tab.bQ Tab.wQ (fun r s => Tab.kapQ r s + 1)'
red bound F21_5/Row000 'theorem row(.*?)tab ubar upT Tab' 'theorem row\1tab ubar (upT.map (· - 1)) Tab'
red rowswap F21_5/Tri 'triples_of_rows rfl h000 h001' 'triples_of_rows rfl h001 h000'
red box F21_5/Row000 '\(hA := C000.hA\)' '(hA := ![1, 1, 2])'
echo T000_00x_j0_c0 > $T/bad; if python3 -I $W row F21_5 000 $T/bad > $T/id.log 2>&1; then echo "PLANT_GREEN cellid"; fail=1
elif grep -q 'not in the table' $T/id.log; then echo "PLANT_RED cellid"; else echo "PLANT_BROKEN cellid"; fail=1; fi
rm -rf $D/Cut/F21_5/Plant $T
[ $fail -eq 0 ] && echo "GATE PASS" || echo "GATE FAIL"
