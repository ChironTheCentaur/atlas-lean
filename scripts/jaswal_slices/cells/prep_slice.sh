#!/usr/bin/env bash
# Per-slice modules of the cell-chart sweep (T2f G4b): Slices/<S>/Tab.lean (gen_tab_fex.py, the JASWAL-FINISH
# generator) and Slices/<S>/CellTab.lean (gen_celltab.py), each built. Idempotent: a module that exists is not
# regenerated; lake build is a no-op when built. usage: prep_slice.sh DEPOSIT SLICE_REL SLICE
set -u
DEP=$1; REL=$2; SL=$3
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
B=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL; NS=D4Packing.CasePairs.T2f.$SL
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL
GEN=${TABGEN:-/mnt/project-files/board-1215-sidework/JASWAL-FINISH/generators/gen_tab_fex.py}
exec 9>/tmp/g4b_prep_$SL.lock; flock 9
BAD=${WORK:-/home/user/work}/sweep/prepbad_$SL; [ -f "$BAD" ] && { echo "$SL marked unprepared: $(cat "$BAD")"; exit 1; }
lake build $B.Data > /tmp/prep_$SL.log 2>&1 || { echo "$SL Data build FAILED"; exit 1; }
if [ ! -s "$DP/Tab.lean" ]; then
  SYS_HH="$NS.hh r" WORK=${WORK:-/home/user/work} python3 -I "$GEN" "$ROOT" "$DEP/certificates/$REL" $B.Data $NS \
    "$DP/Tab.lean" $NS.Tab $B.Data $NS.sys "$NS.hn r" >> /tmp/prep_$SL.log 2>&1 || { echo "$SL Tab gen FAILED"; rm -f "$DP/Tab.lean"; exit 1; }
fi
# the generator's L*_eq lemmas need FileTab.boundOf, which this branch does not have and the cells do not use
python3 -I -c "import re,sys; p=sys.argv[1]; s=open(p).read(); t=re.sub(r'theorem L\d{3}_eq : FileTab\.boundOf.*?Rat\.cast_intCast\]\n', '', s, flags=re.S); t != s and open(p, 'w').write(t)" "$DP/Tab.lean"
scripts/jaswal_slices/cells/k16.sh "$SL" "$DP/Tab.lean" >> /tmp/prep_$SL.log 2>&1 || { echo "$SL Tab k16 FAILED"; exit 1; }
lake build $B.Tab >> /tmp/prep_$SL.log 2>&1 || { echo "$SL Tab build FAILED"; mkdir -p "$(dirname "$BAD")"; grep -m1 "error" /tmp/prep_$SL.log > "$BAD"; exit 1; }
# encoding primes: slice_primes.json (slice_primes.py), less 2, 3, 5 which CellTab always has
REL1=${REL#pairs/26-24/slice_}; REL1=${REL1%.json}
# 12-31: a missing file or slice entry used to give an empty list silently (the VM's first run built CellTab without the
# extra primes and stopped later on "fOK false"); now the slice is not prepared
PF=${PRIMES:-/mnt/project-files/board-1215-sidework/BB7-T2f/g4/g4b_runs/slice_primes.json}
if [ -z "${EXTRA_PRIMES:-}" ]; then
  EXTRA_PRIMES=$(python3 -I -c "import json,sys; v=[p for p in json.load(open(sys.argv[1]))[sys.argv[2]] if p > 5]; assert v; print(','.join(map(str, v)))" "$PF" "$REL1" 2>/dev/null) && [ -n "$EXTRA_PRIMES" ] ||
    { echo "$SL NOT PREPARED: no encoding primes for $REL1 in $PF (missing file or entry)"; exit 1; }; fi
[ -s "$DP/CellTab.lean" ] || python3 -I scripts/jaswal_slices/cells/gen_celltab.py "$ROOT" "$SL" "$EXTRA_PRIMES" >> /tmp/prep_$SL.log 2>&1 || { echo "$SL CellTab gen FAILED"; exit 1; }
scripts/jaswal_slices/cells/k16.sh "$SL" "$DP/CellTab.lean" >> /tmp/prep_$SL.log 2>&1 || { echo "$SL CellTab k16 FAILED"; exit 1; }
lake build $B.CellTab >> /tmp/prep_$SL.log 2>&1 || { echo "$SL CellTab build FAILED"; exit 1; }
S=${RUNS:-/mnt/project-files/board-1215-sidework/BB7-T2f/g4/g4b_runs}/slices/$SL; mkdir -p "$S"
cmp -s "$DP/Tab.lean" "$S/Tab.lean" || cp "$DP/Tab.lean" "$S/Tab.lean"; cmp -s "$DP/CellTab.lean" "$S/CellTab.lean" || cp "$DP/CellTab.lean" "$S/CellTab.lean"
echo "$SL prepared"
