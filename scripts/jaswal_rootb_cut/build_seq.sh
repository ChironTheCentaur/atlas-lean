#!/bin/bash
# Build the given modules one at a time (one Lean process at a time), report wall + peak RSS each.
cd ${ATLAS:-/home/user/atlas-lean}; export PATH=$HOME/.elan/bin:$PATH
# Several workers share one container: every module reserves memory in a FIFO, container-wide pool (memslot.py,
# R2820_MEMBUDGET GB, default 15): 9 GB for a module of a two-sweep cell (R2820_HEAVY=1; some reach 11-13 GB),
# 3 GB for a main module, 5 GB otherwise (light D/P/T/Q modules: 2-4 GB anon, RSS 6-8 GB incl. shared oleans). Free-memory waits alone let two
# growing modules OOM-kill each other. A retry after an OOM kill reserves the whole pool (15).
GEN=$(dirname "$(readlink -f "$0")")
for M in "$@"; do
  f=$(echo $M | tr . /).lean; t0=$(date +%s)
  for try in 1 2; do  # one retry: a kill (OOM, exit 137) has been seen to be transient
    mx=0
    case $M in *_D|*_P[0-9]*|*_T|*_T[0-9]*|*_Q*) G=5 ;; *) G=3 ;; esac
    [ "${R2820_HEAVY:-0}" = 1 ] && G=9
    [ $try = 2 ] && G=15   # after an OOM kill: retry alone in the container
    python3 -I $GEN/memslot.py $G -- lake build $M > /tmp/bs_$$.log 2>&1 & L=$!
    while kill -0 $L 2>/dev/null; do sleep 3; for p in $(pgrep -f "bin/lean .*$f"); do r=$(ps -o rss= -p $p 2>/dev/null); [ -n "$r" ] && [ $r -gt $mx ] && mx=$r; done; done
    wait $L; rc=$?
    { [ $rc -eq 0 ] || ! grep -qE "code (137|247)" /tmp/bs_$$.log; } && break   # 247: also seen for an OOM kill
    echo "RETRY $M try$try killed (137) peak=$((mx/1000))MB, retrying"
  done
  echo "$M rc=$rc $(( $(date +%s)-t0 ))s peak=$((mx/1000))MB"
  [ $rc -ne 0 ] && { grep -A3 "error" /tmp/bs_$$.log | grep -v "^warning" | head -12 | cut -c1-300; exit 1; }
done
