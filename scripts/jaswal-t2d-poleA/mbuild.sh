#!/bin/bash
# mbuild.sh MOD LOG : lake build one module; wall time and peak summed RSS of lean processes (2 s samples).
export PATH=$HOME/.elan/bin:$PATH
M=$1; L=$2
cd /home/user/atlas-lean
( pk=0; while :; do s=$(ps -C lean -o rss= | awk '{t+=$1} END{print t+0}'); [ $s -gt $pk ] && pk=$s && echo $pk > $L.rss; sleep 2; done ) & S=$!
t0=$(date +%s); lake build $M > $L.out 2>&1; rc=$?; t1=$(date +%s)
kill $S; pk=$(cat $L.rss 2>/dev/null || echo 0)
echo "$M rc=$rc wall=$((t1-t0))s lean_rss_peak=$((pk/1024))MB" > $L
cat $L
