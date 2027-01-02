#!/bin/bash
# build_split.sh CHART: build the split modules of one chart one at a time (D, P*, S*, top), each in its own
# lake call, logging seconds and peak RSS (MB) per module to $R/<CHART>.split.log. Restart-proof: a module whose
# already built is a no-op for lake (one lake call per module, so lake never builds two at once).
C=$1; A=${ATL:-/home/user/atlas3}; R=${R:-$A/.split-logs}; mkdir -p $R
M=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F
D=$A/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Triples/B2_06F
export PATH=$HOME/.elan/bin:$PATH; cd $A; L=$R/$C.split.log; touch $L
mods="${C}_D"; for g in P S K_; do mods="$mods $(cd $D; ls ${C}_$g*.lean 2>/dev/null | sed "s/\.lean$//" | sort -V | tr '\n' ' ')"; done
[ -f $D/${C}_C.lean ] && mods="$mods ${C}_C"; mods="$mods $C"   # dependency order: lake never builds two modules at once
for m in $mods; do
  sh=$(sha256sum $D/$m.lean | cut -c1-16)   # always ask lake: it no-ops when the olean is current
  ( pk=0; while sleep 3; do r=$(ps -eo rss,args | grep "bin/lean .*/$m.lean" | grep -v grep | awk '{s+=$1} END {print s+0}'); [ "$r" -gt "$pk" ] && pk=$r && echo $pk > $R/.pk; done ) & mon=$!
  echo 0 > $R/.pk; t0=$(date +%s); timeout ${TMO:-3300} lake build $M.$m > $R/$m.log 2>&1; rc=$?; kill $mon 2>/dev/null
  pk=$(( $(cat $R/.pk) / 1024 )); dt=$(( $(date +%s) - t0 ))
  if [ $rc = 0 ] && ! grep -q "^error" $R/$m.log; then echo "$m OK $sh ${dt}s ${pk}MB" >> $L; else echo "$m FAIL rc=$rc ${dt}s ${pk}MB" >> $L; echo "$C FAIL at $m"; exit 1; fi
done
echo "$C ALL OK"
