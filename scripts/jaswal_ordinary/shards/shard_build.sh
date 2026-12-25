#!/bin/bash
# Build one cloud shard of the PC's ordinary charts on engine B, restart-proof.
# usage: bash shard_build.sh S<k> <your jaswal-sp4-data branch>      (run from anywhere; loops until done or STOP)
# Needs: ~/atlas-lean on claude/project-thread-lxv92q @ >= 0b5b6a7881e (check_engine.py: ENGINE_B_OK 62beb263...),
# elan Lean 4.36 + the Mathlib cache built there, and ~/jaswal-sp4-data cloned on <branch>.
# Restart safety: ord_driver.py skips every chart with an engine-B .done for its current source; OUT is on local
# disk, so every 45 min the new .done/.tgz go to the branch as ordinary-oleans-B/<S>/part<k>.tar (+ .sha256), and
# each finished file as ordinary-oleans-B/<file>.tgz (+ .sha256). After a container restart, unpack the parts
# into OUT (tar xf ... -C $OUT) and rerun: at most one chart per restart is lost.
set -u
S=$1; BR=$2
# Defaults follow the checkout this script sits in (cloud containers have HOME=/root but clones in /home/user).
A=${ATLAS:-$(cd "$(dirname "$0")/../../.." && pwd)}; R=$(dirname "$A")
J=${JDATA:-$R/jaswal-sp4-data}; OUT=${OUT:-$R/w/$S}
M=$A/scripts/jaswal_ordinary/shards/$S.tsv
EB=62beb2639fcabe597fd0ee5aa8d59650c0cdeeaa44225ef03962f715da21bf4d; O=ordinary-oleans-B
export PATH=$HOME/.elan/bin:$PATH
mkdir -p $OUT $J/$O/$S; [ -f $M ] || { echo "no manifest $M"; exit 2; }
push() { git -C $J add -A $O && git -C $J commit -q -m "$1

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>" && for i in 1 2 4 8; do git -C $J push -q origin $BR && return 0; sleep $((i*5)); done; return 1; }
while [ ! -f $OUT/STOP ]; do
  n=$(cat $OUT/*/*.done 2>/dev/null | grep -c "\"engine\": \"$EB\"")
  if ! pgrep -f "ord_driver.py $M " > /dev/null; then
    # relaunch only while the last pass made progress; a pass that added nothing means every chart is done or
    # skipped (out of memory twice), so record the final count and stop after this loop's bundles
    if [ -f $OUT/.launch_n ] && [ "$(cat $OUT/.launch_n)" = "$n" ] && tail -1 $OUT/driver.out | grep -q 'pass complete'; then
      grep ENGINE_B_DONE $OUT/driver.out | tail -1 >> $OUT/sup.log
      grep '"step": "skip"' $OUT/state.jsonl 2>/dev/null | sort -u >> $OUT/sup.log; touch $OUT/STOP
    else
      echo $n > $OUT/.launch_n
      ATLAS=$A nohup python3 $A/scripts/jaswal_ordinary/ord_driver.py $M $OUT --workers 1 --build-only >> $OUT/driver.out 2>&1 &
      echo "$(date -u +%H:%MZ) launched driver ($n done)" >> $OUT/sup.log; sleep 5
    fi
  fi
  for f in $(cut -f1 $M | sort -u); do
    want=$(awk -v f=$f -F"\t" '$1==f' $M | wc -l)
    have=$(cat $OUT/$f/*.done 2>/dev/null | grep -c "\"engine\": \"$EB\"")
    all=$(ls $OUT/$f/*.done 2>/dev/null | wc -l)
    # a file is bundled when it is complete, or at the end with what was built (skipped charts listed in sup.log)
    if { [ "$have" -ge "$want" ] || [ -f $OUT/STOP ]; } && [ "$have" -gt 0 ] && [ "$have" -eq "$all" ] && [ ! -f $J/$O/$f.tgz ]; then
      ( cd $OUT/$f && tar czf $J/$O/$f.tgz *.tgz *.done ) \
      && [ $(tar tzf $J/$O/$f.tgz | grep -c "\.done$") -eq $have ] \
      && ( cd $OUT/$f && sha256sum *.tgz ) > $J/$O/$f.sha256 \
      && push "ordinary chart oleans on engine B: $f ($have charts, cloud shard $S)" \
      && echo "$(date -u +%H:%MZ) pushed $f ($have)" >> $OUT/sup.log || echo "$(date -u +%H:%MZ) BUNDLE FAIL $f" >> $OUT/sup.log
    fi
  done
  T=$OUT/.stamp; if [ ! -f $T ] || [ $(( $(date +%s) - $(stat -c %Y $T) )) -ge 2700 ]; then
    touch $OUT/.new; ( cd $OUT; if [ -f $T ]; then find . -name '*.done' -newer $T -o -name '*.tgz' -newer $T; else find . -name '*.done' -o -name '*.tgz'; fi ) > $OUT/.list
    if [ -s $OUT/.list ]; then k=$(date -u +%m%dT%H%MZ); P=$J/$O/$S/part_$k.tar
      ( cd $OUT && tar cf $P -T .list ) && [ $(tar tf $P | wc -l) -eq $(wc -l < $OUT/.list) ] \
      && ( cd $J/$O/$S && sha256sum part_$k.tar > part_$k.tar.sha256 ) && push "ordinary shard $S: part $k ($(wc -l < $OUT/.list) files)" \
      && { mv $OUT/.new $T; echo "$(date -u +%H:%MZ) part $k $(wc -l < $OUT/.list)" >> $OUT/sup.log; } || echo "$(date -u +%H:%MZ) PART FAIL" >> $OUT/sup.log
    else mv $OUT/.new $T; fi
  fi
  [ -f $OUT/STOP ] && break
  sleep 300
done
echo "$(date -u +%H:%MZ) stopped" >> $OUT/sup.log
