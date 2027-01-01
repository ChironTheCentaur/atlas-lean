#!/bin/bash
# Job A of c2624 pA on the spot VM: Lake-build every committed tabA module on this checkout (#1012 names).
# Restart: rerun the same line. Lake skips modules already built; the ledger records rc + sha256 per module;
# outputs go to $BKT every module and at the end.
set -u
cd "$(git rev-parse --show-toplevel)"
COMMIT=${COMMIT:-$(git rev-parse HEAD)}; JOBS=${JOBS:-12}; MINFREE=${MINFREE:-24}
BKT=${BKT:-gs://rhlabwork-atlas-vm-1209/poleA-2026-12-31}
O=$HOME/poleA; mkdir -p $O/logs; L=$O/ledger.tsv; touch $L
P=MathlibExt.Geometry.SpherePackingDimensionFour
[ "$(git rev-parse HEAD)" = "$COMMIT" ] || { echo "WRONG COMMIT"; exit 2; }
lake exe cache get > $O/logs/cache.log 2>&1
# phase 1: light modules in one lake call (shared deps, 26-33 s each in a 15 GB box)
LIGHT="$P.MarkedBound.Bridge.CountRows $P.MarkedBound.Bridge.CountCells $P.Cases.Pairs.T2dScalarsA"
for f in MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Data/T2dA*.lean; do
  LIGHT="$LIGHT $P.Cases.Pairs.T2d.Data.$(basename $f .lean)"; done
lake build $LIGHT > $O/logs/light.log 2>&1; echo -e "light\t$?" >> $L
gsutil -q cp $L $O/logs/light.log $BKT/ 2>/dev/null
# phase 2: heavy leaves (Psd ~6 min, Pairs ~28 min at 6.9 GB), one lake process each, JOBS at a time
one() {
  m=$1; f=$(echo $m | tr . /).lean; s=$(sha256sum $f | cut -c1-16)
  grep -q "^$m	0	$s" $L && exit 0
  while [ $(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo) -lt $MINFREE ]; do sleep 30; done
  t0=$SECONDS; lake build $m > $O/logs/$m.log 2>&1; rc=$?
  grep -q "error:" $O/logs/$m.log && rc=9
  echo -e "$m\t$rc\t$s\t$((SECONDS-t0)) s" >> $L
  gsutil -q cp $L $O/logs/$m.log $BKT/ 2>/dev/null; exit 0
}
export -f one; export L O MINFREE BKT
ls MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Pairs/PA*.lean \
   MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Psd/T2dA*.lean | sed 's/\.lean$//; s#/#.#g' \
  | xargs -P $JOBS -I{} bash -c 'one {}'
bash scripts/jaswal-t2d-poleA/gate_poleA.sh > $O/gate.out 2>&1
gsutil -q cp $O/gate.out $L $BKT/ 2>/dev/null
tar czf $O/oleans.tgz .lake/build/lib/lean/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/*/*A2_* \
  .lake/build/lib/lean/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2dScalarsA.* \
  .lake/build/lib/lean/MathlibExt/Geometry/SpherePackingDimensionFour/MarkedBound/Bridge/Count{Rows,Cells}.*
gsutil -q cp $O/oleans.tgz $BKT/ 2>/dev/null
tail -1 $O/gate.out; echo "POLEA DONE"; touch $O/POLEA.DONE
