#!/bin/bash
# Gate for the ladder field assembly (Ladder/Assembly.lean, Ladder/Bind/F*Cert.lean, Ladder/Fields.lean).
# Usage (atlas-lean root, elan on PATH, Ladder/Bind/F*, Beta, F*Scalars built or restored): gate_asm.sh OUT
#   1. regenerate: gen_cert.py + gen_fields.py reproduce the committed modules byte for byte (sha256 listed)
#   2. build every module; #print axioms of every exported theorem shows the standard axioms only
#   3. planted errors, each in a copy under Ladder/Bind/Plant/ that must FAIL to build: wrong side theorem,
#      another file's hβ, a triple bound off by one in the named input, two rungs swapped in the field,
#      a cut-file input that covers one row too few, and a sorry (which builds; the axiom check must catch it)
# Prints GATE PASS only if every step passed. Each plant is checked to have changed the text.
set -u
OUT=$1
exec > >(tee "$OUT") 2>&1
PKG=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder
DIR=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder
FILES="F22_6 F22_7 F22_8 F22_9 F23_5 F23_6 F23_7 F23_8"
fail=0
echo "head $(git rev-parse HEAD)  date $(date -u +%FT%TZ)"
echo "== 1. regenerate"
for f in $FILES; do cp $DIR/Bind/${f}Cert.lean /tmp/gate_asm_$f.lean; done; cp $DIR/Fields.lean /tmp/gate_asm_Fields.lean
python3 -I scripts/jaswal_ladder/uv/gen_cert.py > /dev/null; python3 -I scripts/jaswal_ladder/uv/gen_fields.py > /dev/null
for f in $FILES; do
  if cmp -s $DIR/Bind/${f}Cert.lean /tmp/gate_asm_$f.lean; then echo "REGEN_OK ${f}Cert $(sha256sum < $DIR/Bind/${f}Cert.lean | cut -c1-64)"
  else echo "REGEN_DIFF ${f}Cert"; fail=1; fi
done
if cmp -s $DIR/Fields.lean /tmp/gate_asm_Fields.lean; then echo "REGEN_OK Fields $(sha256sum < $DIR/Fields.lean | cut -c1-64)"; else echo "REGEN_DIFF Fields"; fail=1; fi
sha256sum $DIR/Assembly.lean | sed 's/^/SHA /'
echo "== 2. build + axioms"
lake build $PKG.Assembly $PKG.Fields > /tmp/gate_asm_build.log 2>&1
rc=$?; echo "BUILD_RC=$rc"; [ $rc -eq 0 ] || { grep -m5 "error" /tmp/gate_asm_build.log; fail=1; }
AX=/tmp/gate_asm_ax.lean
{ echo "import $PKG.Fields"
  for t in markedData_ladder flow_affP; do echo "#print axioms D4Packing.CasePairs.Ladder.LAsm.$t"; done
  for f in $FILES; do for t in cert hh hn hpos capsS3; do echo "#print axioms D4Packing.CasePairs.Ladder.$f.Cert.$t"; done; done
  for t in certLadder22F_of cert23Steps_of; do echo "#print axioms D4Packing.CasePairs.Ladder.Fields.$t"; done; } > $AX
lake env lean $AX > /tmp/gate_asm_ax.out 2>&1
want=$(( 2 + 8 * 5 + 2 ))
nstd=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" /tmp/gate_asm_ax.out)
nall=$(grep -c "depends on axioms" /tmp/gate_asm_ax.out)
echo "AXIOMS std=$nstd of $nall lines, want $want"
[ "$nstd" -eq "$want" ] && [ "$nall" -eq "$want" ] || { head /tmp/gate_asm_ax.out; fail=1; }
echo "== 3. plants (each must fail)"
mkdir -p $DIR/Bind/Plant
plant() {  # name src (path under Ladder/, no .lean) old new [axiom]
  local name=$1 src=$2 old=$3 new=$4 ax=${5:-}
  local dst=$DIR/Bind/Plant/$name.lean
  python3 -I - "$DIR/$src.lean" "$dst" "$old" "$new" "$name" <<'EOF'
import sys, re
s = open(sys.argv[1]).read(); old, new, name = sys.argv[3], sys.argv[4], sys.argv[5]
assert s.count(old) >= 1, 'plant text not found: ' + old
s = s.replace(old, new, 1)
# rename the module's own namespace so the copy does not clash with the original
m = re.search(r'^namespace (\S+)$', s, re.M); ns = m.group(1)
s = s.replace('namespace %s\n' % ns, 'namespace %s.Plant%s\n' % (ns, name)).replace('end %s\n' % ns, 'end %s.Plant%s\n' % (ns, name))
open(sys.argv[2], 'w').write(s)
EOF
  if [ $? -ne 0 ]; then echo "PLANT_BROKEN $name"; fail=1; return; fi
  cmp -s $dst $DIR/$src.lean && { echo "PLANT_NOCHANGE $name"; fail=1; return; }
  lake build $PKG.Bind.Plant.$name > /tmp/gate_plant_$name.log 2>&1; local rc=$?
  if [ -n "$ax" ]; then
    printf 'import %s\n#print axioms %s\n' "$PKG.Bind.Plant.$name" "$ax" > /tmp/gate_plant_ax.lean
    if [ $rc -eq 0 ] && lake env lean /tmp/gate_plant_ax.lean 2>&1 | grep -q sorryAx; then echo "PLANT_RED $name (builds, sorryAx caught)"
    else echo "PLANT_GREEN $name rc=$rc"; fail=1; fi
  else
    if [ $rc -ne 0 ] && grep -q "error" /tmp/gate_plant_$name.log; then echo "PLANT_RED $name ($(grep -m1 -o 'error: [^:]*:[0-9]*:[0-9]*: [A-Za-z ]*' /tmp/gate_plant_$name.log | sed 's|.*/||'))"
    else echo "PLANT_GREEN $name rc=$rc"; fail=1; fi
  fi
}
# the side theorem of the next rung (wrong window, sigma and mark bounds)
plant side Bind/F22_6Cert "  sideL22_0.certF" "  sideL22_1.certF"
# hβ of another file
plant beta Bind/F23_5Cert "Beta.beta_F23_5 r s ha hb" "Beta.beta_F23_6 r s ha hb"
# the named input's triple bound one unit too strong does not give the field's rows (bounds must be Scal.Lt)
plant tbound Bind/F22_8Cert "(Bind.wR t.2.2 t.2.1) (Scal.Lt t)" "(Bind.wR t.2.2 t.2.1) (Scal.Lt t - 1)"
# two rungs of the field swapped
plant swap Fields "  · exact F22_6.Cert.cert t6 p6
  · exact F22_7.Cert.cert t7 p7" "  · exact F22_7.Cert.cert t7 p7
  · exact F22_6.Cert.cert t6 p6"
# the cut-file input covers m = 3 only (not m = 4)
plant cut Fields "(hcut : ∀ r ∈ rungs23d, r.1 ≤ 2 →" "(hcut : ∀ r ∈ rungs23d, r.1 ≤ 1 →"
# sorry: builds, the axiom check must see it
plant sorry Bind/F23_6Cert "/-- **The field's entry" "theorem planted : (1 : ℕ) = 2 := by sorry

/-- **The field's entry" "D4Packing.CasePairs.Ladder.F23_6.Cert.Plantsorry.planted"
rm -rf $DIR/Bind/Plant .lake/build/lib/lean/$DIR/Bind/Plant .lake/build/ir/$DIR/Bind/Plant
if [ $fail -eq 0 ]; then echo "GATE PASS"; else echo "GATE FAIL"; fi
