#!/bin/bash
# Build the given modules one at a time (one Lean process at a time), report wall + peak RSS each.
cd ${ATLAS:-/home/user/atlas-lean}; export PATH=$HOME/.elan/bin:$PATH
# R2820_HEAVY=1 (two-sweep cells: single modules reach 11-13 GB): this cell's modules run alone in the container.
# It registers in /tmp/r2820_want/ for the whole cell; light cells don't start a module while anyone is registered,
# and every module holds /tmp/r2820_cell.lock (heavy exclusive, light shared).
mkdir -p /tmp/r2820_want
if [ "${R2820_HEAVY:-0}" = 1 ]; then W=/tmp/r2820_want/$$; touch $W; trap 'rm -f $W' EXIT; LKM=-x; else LKM=-s; fi
for M in "$@"; do
  f=$(echo $M | tr . /).lean; t0=$(date +%s)
  for try in 1 2; do  # one retry: a kill (OOM, exit 137) has been seen to be transient
    mx=0
    # several workers share one container: start a module only with R2820_MINFREE MB available (default 6000),
    # and build tree modules (_T*, ~11 GB peak) one at a time per container (flock); an OOM kill came from three
    # tree modules at once
    for w in $(seq 1 200); do
      av=$(awk '/MemAvailable/{print int($2/1000)}' /proc/meminfo); [ $av -ge ${R2820_MINFREE:-6000} ] && break; sleep 6
    done
    if [ $LKM = -s ]; then for w in $(seq 1 600); do [ -z "$(ls /tmp/r2820_want)" ] && break; sleep 5; done; fi
    case $M in *_T|*_T[0-9]*) LK=/tmp/r2820_tree.lock ;; *) LK=/tmp/r2820_none_$$.lock ;; esac
    flock $LKM /tmp/r2820_cell.lock flock $LK lake build $M > /tmp/bs_$$.log 2>&1 & L=$!
    while kill -0 $L 2>/dev/null; do sleep 3; for p in $(pgrep -f "bin/lean .*$f"); do r=$(ps -o rss= -p $p 2>/dev/null); [ -n "$r" ] && [ $r -gt $mx ] && mx=$r; done; done
    wait $L; rc=$?
    { [ $rc -eq 0 ] || ! grep -q "code 137" /tmp/bs_$$.log; } && break
    echo "RETRY $M try$try killed (137) peak=$((mx/1000))MB, retrying"
  done
  echo "$M rc=$rc $(( $(date +%s)-t0 ))s peak=$((mx/1000))MB"
  [ $rc -ne 0 ] && { grep -A3 "error" /tmp/bs_$$.log | grep -v "^warning" | head -12 | cut -c1-300; exit 1; }
done
