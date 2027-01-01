#!/bin/bash
# meas.sh LOG cmd...  : runs cmd, logs wall seconds and peak total RSS (MB) of lean/lake processes
LOG=$1; shift
s=$(date +%s); "$@" > $LOG 2>&1 & pid=$!
peak=0
while kill -0 $pid 2>/dev/null; do
  r=$(ps -eo rss,comm | awk '$2 ~ /lean|lake/ {s+=$1} END {print int(s/1024)}')
  [ "$r" -gt "$peak" ] && peak=$r
  sleep 1
done
wait $pid; rc=$?
echo "MEAS rc=$rc wall_s=$(( $(date +%s) - s )) peak_rss_mb=$peak" >> $LOG
