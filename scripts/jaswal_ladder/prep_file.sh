#!/bin/bash
# prep_file.sh N m [--triples-only] : Data + FastTab modules for deposit file ladders/N<N>/m<m>.json (one piece, ~3 min)
set -e; . $(dirname $0)/env.sh
N=$1; m=$2; NAME=F${N}_$m
mkdir -p $LDIR/Data $RUNS/$NAME
python3 -I $KIT/gen_data.py $DEP/checker/marked $DEP/certificates/ladders/N$N/m$m.json $KIT/sideconds_lad.json $N $m \
  $LDIR/Data/$NAME.lean $NAME $3
sed -i "s/^namespace D4Packing.CasePairs.Ordinary.$NAME\$/namespace D4Packing.CasePairs.Ladder.$NAME/; s/^end D4Packing.CasePairs.Ordinary.$NAME\$/end D4Packing.CasePairs.Ladder.$NAME/" $LDIR/Data/$NAME.lean
grep -q "^open D4Packing.CasePairs.Ordinary\$" $LDIR/Data/$NAME.lean || \
  sed -i "s/^namespace D4Packing.CasePairs.Ladder.$NAME\$/namespace D4Packing.CasePairs.Ladder.$NAME\n\nopen D4Packing.CasePairs.Ordinary/" $LDIR/Data/$NAME.lean
cd $ATLAS
lake build $LPKG.Data.$NAME ${LPKG%.Ladder}.T2a.FExBridge   # TabDump imports FExBridge
sed "s/@NAME@/$NAME/g" $KIT/TabDump.lean.in > $RUNS/$NAME/TabDump.lean
lake env lean $RUNS/$NAME/TabDump.lean > $RUNS/$NAME/dump.txt
python3 -I $KIT/mktab.py $RUNS/$NAME/dump.txt $LDIR/Data/$NAME.lean $NAME $LDIR/${NAME}Tab.lean
lake build $LPKG.${NAME}Tab
echo "PREP_OK $NAME data_sha=$(sha256sum $LDIR/Data/$NAME.lean | cut -c1-16) tab_sha=$(sha256sum $LDIR/${NAME}Tab.lean | cut -c1-16)"
