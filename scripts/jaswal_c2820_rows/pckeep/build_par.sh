#!/bin/bash
# build_seq.sh with an option to build the _T modules of a cell N at a time (pckeep, 2026-12-28).
# usage: same as build_seq.sh (module names in build order). R2820_TPAR=N (default 1).
#   N=1: exactly build_seq.sh of the kit (R2820_GEN), nothing else runs.
#   N>1: every other module still goes through build_seq.sh one at a time; each run of consecutive _T/_T<k> modules is
#        cut into chunks of N, and each chunk is ONE `lake build T_a .. T_b` under one memslot reservation of N x the
#        per-module reservation (capped at R2820_MEMBUDGET), so the chunk shares the same container-wide memory pool.
#        The _T modules import only the cell's _D (and the shared cut tables), never each other, so lake builds a
#        chunk's modules side by side. A rerun skips finished modules: lake rebuilds only what is not up to date.
#        A chunk killed for memory (137/247) is rebuilt with build_seq.sh one module at a time (its own retry).
#        Any other failure: the chunk's error lines, then exit 1 (the cell fails, as with build_seq.sh).
# Output lines as build_seq.sh: "<module> rc=<rc> <s>s peak=<MB>MB" per module, a chunk's wall time on each of its
# modules, then for N>1 one line "TPAR chunks=<c> n=<N>".
GEN=${R2820_GEN:-$(dirname "$(readlink -f "$0")")/../../jaswal_rootb_cut}
N=${R2820_TPAR:-1}
[ "$N" -le 1 ] && exec bash $GEN/build_seq.sh "$@"
cd ${ATLAS:-/home/user/atlas-lean}; export PATH=$HOME/.elan/bin:$PATH
BUD=${R2820_MEMBUDGET:-15}; [ "${R2820_HEAVY:-0}" = 1 ] && G1=5 || G1=6
seq1() {  # build_seq.sh on "$@"; its exit status is NOT used (it ends on a test that is false on success): each
         # module must have its own " rc=0 " line
  local o m; o=$(bash $GEN/build_seq.sh "$@"); echo "$o"
  for m in "$@"; do echo "$o" | grep -q "^$m rc=0 " || exit 1; done
}
istee() { case $1 in *_T|*_T[0-9]*) return 0;; esac; return 1; }
nch=0
chunk() {  # build "$@" (all _T) in one lake call
  [ $# = 0 ] && return 0
  local t0=$(date +%s) g=$(( $# * G1 )) L rc m f r; [ $g -gt $BUD ] && g=$BUD
  declare -A mx; for m in "$@"; do mx[$m]=0; done
  python3 -I $GEN/memslot.py $g -- lake build "$@" > /tmp/bp_$$.log 2>&1 & L=$!
  while kill -0 $L 2>/dev/null; do sleep 3
    for m in "$@"; do f=$(echo $m | tr . /).lean
      for p in $(pgrep -f "bin/lean .*$f"); do r=$(ps -o rss= -p $p 2>/dev/null); [ -n "$r" ] && [ $r -gt ${mx[$m]} ] && mx[$m]=$r; done
    done
  done
  wait $L; rc=$?; nch=$((nch+1))
  if [ $rc -ne 0 ] && grep -qE "code (137|247)" /tmp/bp_$$.log; then
    echo "TPAR chunk of $# killed for memory: one at a time"; seq1 "$@"; return 0; fi
  for m in "$@"; do echo "$m rc=$rc $(( $(date +%s)-t0 ))s peak=$((${mx[$m]}/1000))MB"; done
  [ $rc -ne 0 ] && { grep -A3 "error" /tmp/bp_$$.log | grep -v "^warning" | head -12 | cut -c1-300; exit 1; }
  return 0
}
cur=()
for M in "$@"; do
  if istee $M; then cur+=($M); [ ${#cur[@]} -ge $N ] && { chunk "${cur[@]}"; cur=(); }; continue; fi
  chunk "${cur[@]}"; cur=()
  seq1 $M
done
chunk "${cur[@]}"
echo "TPAR chunks=$nch n=$N"
