#!/bin/bash
# gen_box.sh FILE TYPE CID..: write the box chart sources (three rounding widths; F27_24B_3 t000 c00 needs --B 40). Skips written ones.
# CERTS, WORK (with files.tsv), LEAN_LOCK from the environment; put a `flock` that calls memslot.py first in PATH to share the pool.
export ATLAS=${ATLAS:-/home/user/atlas-lean} WORK=${WORK:-/home/user/work} LEAN_LOCK=${LEAN_LOCK:-/tmp/leanlock} CERTS=${CERTS:?certificates directory} BOXGB=${BOXGB:-6}
export PATH=$WORK/shim:$HOME/.elan/bin:$PATH
f=$1; t=$2; shift 2
for c in "$@"; do
 [ -e $ATLAS/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2b/Triples/$f/T${t}_$c.lean ] && { echo $f $t $c have; continue; }
 read cid F J <<< $(python3 $ATLAS/scripts/jaswal_t2b/gen_dispatch.py list t$t | grep "^$c ")
 for ga in "--B 32 --max-boxes 30000" "--B 40 --max-boxes 60000" "--B 48 --max-boxes 400000"; do
 GENARGS="$ga" bash $ATLAS/scripts/jaswal_t2b/gen_chart.sh $f t$t "$F" "$J" $c > /tmp/gb_$f$t$c.log 2>&1; rc=$?; [ $rc = 0 ] && break; done; (exit $rc); echo $f $t $c rc=$? $(tail -c 150 /tmp/gb_$f$t$c.log | tr '\n' ' ')
done; echo GENBOXDONE $f $t
