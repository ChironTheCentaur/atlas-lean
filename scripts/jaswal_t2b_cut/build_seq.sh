#!/bin/bash
# Build the given modules one at a time (one Lean process at a time), report wall + peak RSS each.
cd ${ATLAS:-/home/user/atlas-lean}; export PATH=$HOME/.elan/bin:$PATH
# Several workers share one container: every module reserves memory in a FIFO, container-wide pool (memslot.py,
# T2BCUT_MEMBUDGET GB, default 14), sized per module kind below (two-sweep cells: T2BCUT_HEAVY=1). Free-memory waits alone let two
# growing modules OOM-kill each other. A retry after an OOM kill reserves the whole pool (15).
GEN=$(dirname "$(readlink -f "$0")")
NP=$(printf "%s\n" "$@" | grep -cE "_P[0-9]+$"); QG=12; [ $NP -le 12 ] && QG=9   # few piece groups: the final sum peaked at 7.2 GB (F27_24B_2)
for M in "$@"; do
  f=$(echo $M | tr . /).lean; t0=$(date +%s)
  for try in 1 2; do  # one retry: a kill (OOM, exit 137) has been seen to be transient
    mx=0
    # reservations from the measured peak RSS of 1,800 built modules (p90, less ~1.5 GB of shared olean pages)
    if [ "${T2BCUT_HEAVY:-0}" = 1 ]; then
      case $M in *_D) G=6 ;; *_P[0-9]*) G=7 ;; *_T|*_T[0-9]*) G=5 ;; *_Q) G=$QG ;; *_Qhelev) G=11 ;; *_QhbG) G=5 ;; *_Q*) G=3 ;; *) G=3 ;; esac
    else
      case $M in *_D|*_P[0-9]*|*_Q*) G=5 ;; *_T|*_T[0-9]*) G=6 ;; *) G=3 ;; esac
    fi
    case $M in *_mmm_j0*_Q) G=12 ;; esac
    # three-sweep cells (28^3 pieces): the data module peaks above 9 GB
    case $M in *_mmm_j012_c*_D|*_mmm_j012_c*_P[0-9]*) G=11 ;; esac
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
