#!/bin/bash
# build one module, log wall + peak RSS (sampled), append to ${WORK:-/home/user/work}/logs/bmod.tsv
export PATH=$HOME/.elan/bin:$PATH
cd ${ATLAS:-/home/user/atlas-lean}
mod=$1; log=${WORK:-/home/user/work}/logs/b_${mod##*.}_$(echo $mod | md5sum | cut -c1-6).log
s=$(date +%s); peak=0
${LEAN_LOCK:+flock $LEAN_LOCK} lake build $mod > $log 2>&1 &
pid=$!
while kill -0 $pid 2>/dev/null; do
  m=$(ps -eo rss,comm | awk '/lean/ {s+=$1} END {print s+0}'); [ "$m" -gt "$peak" ] && peak=$m; sleep 2
done
wait $pid; rc=$?
echo -e "$mod\t$rc\t$(( $(date +%s)-s ))\t$((peak/1024))" >> ${WORK:-/home/user/work}/logs/bmod.tsv
echo "$mod rc=$rc $(( $(date +%s)-s ))s peakMB=$((peak/1024))"
