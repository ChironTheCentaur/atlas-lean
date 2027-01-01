#!/bin/bash
# pairs_one.sh MODDATA : generate + kernel-check the pair-row module of one T2d data module (restart-proof).
# Builds the module with lake (olean for the assembly). Skips when p3/pairs_done/<P>.* exists. Marker = sha256 of the checked module, written only on rc 0.
set -u
R=/mnt/project-files/board-1215-sidework/BB7-T2d/p3
A=/home/user/atlas-lean
M=$1; P=P${M#T2d}
D=$A/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Pairs
export PATH=$HOME/.elan/bin:$PATH
[ -f $R/PAUSE ] && { echo "PAUSED $M"; exit 0; }
ls $R/pairs_done/$P.* >/dev/null 2>&1 && { echo "SKIP $M"; exit 0; }
mkdir -p $D /home/user/w/pairs
cd $A
lake build MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Data.$M MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.PairCut > /home/user/w/pairs/$P.build 2>&1 || { echo "DATAFAIL $M"; exit 1; }
if ! [ -f $R/pairs/$P.lean ]; then
  python3 $R/tools/gen_pairs_t2d.py $A $M $P /home/user/w/pairs/$P.lean > $R/logs/$P.gen 2>&1 || { echo "GENFAIL $M"; exit 1; }
  cp /home/user/w/pairs/$P.lean $R/pairs/$P.lean
fi
cp $R/pairs/$P.lean $D/$P.lean
/home/user/w/runbuild.sh MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Pairs.$P /home/user/w/pairs/$P.log
rc=$?
cp /home/user/w/pairs/$P.log $R/logs/$P.kernel; tail -c 4000 /home/user/w/pairs/$P.log.out > $R/logs/$P.out
if [ $rc -eq 0 ] && ! grep -q "error" /home/user/w/pairs/$P.log.out; then
  s=$(sha256sum $D/$P.lean | cut -c1-16); cp /home/user/w/pairs/$P.log $R/pairs_done/$P.$s; echo "DONE $M $(cat /home/user/w/pairs/$P.log)"
else echo "FAIL $M rc=$rc"; fi
