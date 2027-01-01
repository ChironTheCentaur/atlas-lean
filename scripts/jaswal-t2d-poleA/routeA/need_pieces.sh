#!/bin/bash
# need_pieces.sh ATLAS REV > need405.txt : the batches route A must stage = the Pieces modules imported by the 11 Join
# modules of c2624's rows r3..r13 at REV (6c831b3ccae6 for ROWS_FOR_FINAL.md), one `<S>_<piece>` a line, sorted.
set -eu; A=$1; REV=$2; P=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices
for S in S2275 S2300 S2310 S2318 S2330 S2355 S2385 S2400 S2420 S2430 S2440; do
  git -C "$A" show "$REV:$P/$S/Join.lean" | sed -n "s/^\(public \)\?import MathlibExt\.Geometry\.SpherePackingDimensionFour\.Cases\.Pairs\.T2f\.Slices\.$S\.Pieces\.\([A-Za-z0-9_]*\)\$/${S}_\2/p"
done | sort -u
