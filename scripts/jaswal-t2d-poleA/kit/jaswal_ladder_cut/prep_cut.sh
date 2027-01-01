#!/bin/bash
# prep_cut.sh N m [--triples-only] : everything a ladder cut file needs before its cells: Data + FastTab (the box kit's
# prep_file.sh), one cell table per triple type (gen_cells.py at the type's marks ū, Fourier–Motzkin cells + Cover),
# and the CutTab module; then builds them. One piece, ~10 min. Env ROOTB=X_N22_m5 for the root(b) route (N22 m5).
set -e
CKIT=$(cd $(dirname $0) && pwd); . $CKIT/../jaswal_ladder/env.sh
N=$1; m=$2; NAME=F${N}_$m
bash $CKIT/../jaswal_ladder/prep_file.sh $N $m $3
CD=$LDIR/Cut/$NAME; mkdir -p $CD
python3 -I $CKIT/gen_cuttab.py $CKIT/../jaswal_ladder/sideconds_lad.json $N $m $CD/CutTab.lean ${ROOTB:+--rootb $ROOTB}
read u0 u1 < <(python3 -c "
import json; e=[e for e in json.load(open('$CKIT/../jaswal_ladder/sideconds_lad.json')) if e['pair']==[$N,$m]][0]; print(*e['hLean'])")
U=($u0 $u1)
for T in 000 001 011 111; do
  python3 -I $CKIT/gen_cells.py ${U[${T:0:1}]} ${U[${T:1:1}]} ${U[${T:2:1}]} D4Packing.CasePairs.Ladder.Cut.$NAME.C$T $CD/C$T.lean
done
cd $ATLAS
lake build $LPKG.Cut.$NAME.CutTab $LPKG.Cut.$NAME.C000 $LPKG.Cut.$NAME.C001 $LPKG.Cut.$NAME.C011 $LPKG.Cut.$NAME.C111
echo "PREPCUT_OK $NAME $(cd $CD && sha256sum CutTab.lean C*.lean | cut -c1-16 | tr '\n' ' ')"
