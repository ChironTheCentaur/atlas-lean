#!/bin/bash
# prep_file.sh N m : FastTab module for deposit file ladders/N<N>/m<m>.json (one piece, ~3 min).
# Base-form files (N21): Data/<F> is generated here. Files with extra fields (N22, N23) use the committed DataM/<F>
# (gen_data.py --formdatam), the data module their pair rows, scalars and final certificate are stated for.
set -e; . $(dirname $0)/env.sh
N=$1; m=$2; NAME=F${N}_$m; J=$DEP/certificates/ladders/N$N/m$m.json
mkdir -p $LDIR/Data $RUNS/$NAME
if [ -f $LDIR/DataM/$NAME.lean ]; then
  DD=DataM; S=$(sha256sum $J | cut -d' ' -f1)
  grep -q "$S" $LDIR/DataM/$NAME.lean || { echo "DataM/$NAME.lean was not made from this deposit file ($S)"; exit 1; }
else
  DD=Data
  python3 -I $KIT/gen_data.py $DEP/checker/marked $J $KIT/sideconds_lad.json $N $m $LDIR/Data/$NAME.lean $NAME
  sed -i "s/^namespace D4Packing.CasePairs.Ordinary.$NAME\$/namespace D4Packing.CasePairs.Ladder.$NAME/; s/^end D4Packing.CasePairs.Ordinary.$NAME\$/end D4Packing.CasePairs.Ladder.$NAME/" $LDIR/Data/$NAME.lean
  grep -q "^open D4Packing.CasePairs.Ordinary\$" $LDIR/Data/$NAME.lean || \
    sed -i "s/^namespace D4Packing.CasePairs.Ladder.$NAME\$/namespace D4Packing.CasePairs.Ladder.$NAME\n\nopen D4Packing.CasePairs.Ordinary/" $LDIR/Data/$NAME.lean
fi
cd $ATLAS
lake build $LPKG.$DD.$NAME ${LPKG%.Ladder}.T2a.W19.FExBridge ${LPKG%.Ladder}.T2a.CeilChart ${LPKG%.Ladder}.T2a.FastCut   # `lake env lean` below builds nothing itself
sed "s/@NAME@/$NAME/g; s/@DATA@/$DD/g" $KIT/TabDump.lean.in > $RUNS/$NAME/TabDump.lean
lake env lean $RUNS/$NAME/TabDump.lean > $RUNS/$NAME/dump.txt
python3 -I $KIT/mktab.py $RUNS/$NAME/dump.txt $LDIR/$DD/$NAME.lean $NAME $LDIR/${NAME}Tab.lean $DD $J
lake build $LPKG.${NAME}Tab
echo "PREP_OK $NAME data=$DD data_sha=$(sha256sum $LDIR/$DD/$NAME.lean | cut -c1-16) tab_sha=$(sha256sum $LDIR/${NAME}Tab.lean | cut -c1-16)"
