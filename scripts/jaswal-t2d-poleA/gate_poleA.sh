#!/bin/bash
# Gate for job A. Must end "POLEA GATE PASS". Every check is shown to fail: step 3 builds a sorry plant.
set -u
cd "$(git rev-parse --show-toplevel)"; S=scripts/jaswal-t2d-poleA; L=$HOME/poleA/ledger.tsv; bad=0
# 1: every heavy leaf has a ledger line rc 0 on the current bytes, and light phase rc 0
for f in MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/{Pairs/PA,Psd/T2dA}*.lean; do
  m=$(echo ${f%.lean} | tr / .); s=$(sha256sum $f | cut -c1-16)
  grep -q "^$m	0	$s" $L || { echo "MISSING $m"; bad=1; }; done
grep -q "^light	0" $L || { echo "LIGHT FAIL"; bad=1; }
# 2: axioms
lake env lean $S/Audit.lean > $HOME/poleA/audit.out 2>&1 || bad=1
n=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" $HOME/poleA/audit.out)
t=$(grep -c '^#print axioms' $S/Audit.lean)
[ "$n" = "$t" ] && ! grep -q sorryAx $HOME/poleA/audit.out || { echo "AXIOMS $n/$t"; bad=1; }
echo "axioms $n/$t"
# 3: the audit sees a sorry
lake env lean $S/AuditPlant.lean 2>&1 | grep -q sorryAx && echo "plant red" || { echo "PLANT NOT RED"; bad=1; }
[ $bad = 0 ] && echo "POLEA GATE PASS" || echo "POLEA GATE FAIL"
