#!/bin/bash
# build_chart.sh GENDIR/<Cid> : copy the chart's modules into atlas-lean and build them ONE AT A TIME
# (lake build per module, so at most one heavy kernel check runs), logging wall s + peak RSS per
# module to <Cid>/build.tsv. Exit 0 only if every module built (rc 0, no "error"/"sorry").
set -u
SRC=$1; CID=$(basename $SRC); A=${C2725_A:-/home/user/atlas-lean}
REL=MathlibExt/Geometry/SpherePackingDimensionFour/MarkedBound/Triples/C2725
MODP=MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Triples.C2725.$CID
export PATH=$HOME/.elan/bin:$PATH
mkdir -p $A/$REL/$CID; cp $SRC/*.lean $A/$REL/$CID/
mods=$(python3 -c "import json;print(' '.join(json.load(open('$SRC/plan.json'))['modules']))")
: > $SRC/build.tsv; cd $A
for m in $mods; do
  t0=$(date +%s.%N); peak=0
  lake build $MODP.$m > $SRC/build_$m.log 2>&1 &
  pid=$!
  while kill -0 $pid 2>/dev/null; do
    for p in $(pgrep -f "lean.*$CID" ) ; do r=$(awk '/VmRSS/{print $2}' /proc/$p/status 2>/dev/null); [ -n "$r" ] && [ "$r" -gt "$peak" ] && peak=$r; done
    sleep 0.5
  done
  wait $pid; rc=$?
  t1=$(date +%s.%N)
  printf '%s\t%s\trc=%s\t%.1f\t%d\n' "$CID" "$m" "$rc" "$(echo "$t1-$t0"|bc)" $((peak/1024)) | tee -a $SRC/build.tsv
  if [ $rc != 0 ] || grep -qE "error|declaration uses .sorry" $SRC/build_$m.log; then echo "FAIL $CID $m"; exit 1; fi
done
echo "OK $CID"
