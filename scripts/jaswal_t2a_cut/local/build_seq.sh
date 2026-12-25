#!/bin/bash
# Build the given modules one at a time (one Lean process at a time), report wall + peak RSS each.
cd /home/user/atlas-lean; export PATH=$HOME/.elan/bin:$PATH
for M in "$@"; do
  f=$(echo $M | tr . /).lean; t0=$(date +%s)
  for try in 1 2 3 4; do  # retries: a kill (OOM, exit 137) is usually another job's peak; wait it out
    mx=0
    lake build $M > /tmp/bs_$$.log 2>&1 & L=$!
    while kill -0 $L 2>/dev/null; do sleep 3; for p in $(pgrep -f "bin/lean .*$f"); do r=$(ps -o rss= -p $p 2>/dev/null); [ -n "$r" ] && [ $r -gt $mx ] && mx=$r; done; done
    wait $L; rc=$?
    { [ $rc -eq 0 ] || ! grep -q "code 137" /tmp/bs_$$.log; } && break
    echo "RETRY $M try$try killed (137) peak=$((mx/1000))MB, retrying"; sleep $((60*try))
  done
  echo "$M rc=$rc $(( $(date +%s)-t0 ))s peak=$((mx/1000))MB"
  [ $rc -ne 0 ] && { grep -A3 "error" /tmp/bs_$$.log | grep -v "^warning" | head -12 | cut -c1-300; exit 1; }
done
