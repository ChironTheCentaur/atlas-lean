#!/bin/bash
# Cloud share of the chart BUILDS (agreed split: the cloud builds files listed in $L/SHARE, the PC the rest).
# Restart-proof: ord_driver skips charts with a sha-bound .done marker; every hour the new markers + olean
# tarballs are bundled into one checked tar in the project folder; each finished file is bundled
# (all chart oleans + .done markers) and pushed to jaswal-sp4-data branch claude/project-thread-lxv92q,
# path ordinary-oleans/<file>.tgz, for the PC's final build_closed.sh.
PF=/mnt/project-files/board-1215-sidework/BB7-T2e/r3; L=/home/user/w/build; J=/home/user/jaswal-sp4-data
# Engine B (JASWAL-FINISH/engine/ENGINE_B.json): bundles go to ordinary-oleans-B/, and a file is bundled only
# when all its .done markers record this digest. The engine-A outputs were moved to /home/user/w/build_engineA.
EB=62beb2639fcabe597fd0ee5aa8d59650c0cdeeaa44225ef03962f715da21bf4d; O=ordinary-oleans-B
export PATH=$HOME/.elan/bin:$PATH
while [ ! -f $L/STOP ]; do
  ONLY=$(paste -sd, $L/SHARE)
  pgrep -f "ord_driver.py .* /home/user/w/build " > /dev/null || {
    ATLAS=/home/user/atlas-lean GEN=$PF/pcjob/gen_chart_fex.py PY=/home/user/d4env/bin/python \
    DEP=/home/user/dep/dl/sphere-packing-dimension-4-data nohup python3 $PF/pcjob/ord_driver.py \
      $L/cloud_manifest.tsv /home/user/w/build --workers 1 --build-only --only $ONLY >> $L/driver.out 2>&1 &
    echo "$(date -u +%H:%MZ) launched driver ($ONLY)" >> $L/sup.log; }
  for f in $(cat $L/SHARE); do
    want=$(awk -v f=$f -F"\t" "\$1==f" $L/cloud_manifest.tsv | wc -l)
    have=$(cat $L/$f/*.done 2>/dev/null | grep -c "\"engine\": \"$EB\"")   # markers built on engine B
    all=$(ls $L/$f/*.done 2>/dev/null | wc -l)
    if [ "$have" -ge "$want" ] && [ "$have" -eq "$all" ] && ! git -C $J ls-files --error-unmatch $O/$f.tgz >/dev/null 2>&1; then
      mkdir -p $J/$O; ( cd $L/$f && tar czf $J/$O/$f.tgz *.tgz *.done ) \
      && [ $(tar tzf $J/$O/$f.tgz | grep -c "\.done$") -eq $have ] \
      && ( cd $L/$f && sha256sum *.tgz ) > $J/$O/$f.sha256 \
      && git -C $J add $O/$f.tgz $O/$f.sha256 \
      && git -C $J commit -q -m "ordinary chart oleans on engine B: $f ($have charts, cloud build)

Every .done in the bundle records engine $EB.

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01HBkseBEWVY6gNANdrcfYPh" \
      && { for i in 1 2 4 8; do git -C $J push -q origin claude/project-thread-lxv92q && break; sleep $((i*5)); done; } \
      && echo "$(date -u +%H:%MZ) pushed $f ($want)" >> $L/sup.log || echo "$(date -u +%H:%MZ) BUNDLE FAIL $f" >> $L/sup.log
    fi
  done
  S=$L/.stamp; if [ ! -f $S ] || [ $(( $(date +%s) - $(stat -c %Y $S) )) -ge 3500 ]; then
    touch $L/.new; ( cd $L; if [ -f $S ]; then find . -name '*.done' -newer $S -o -name '*.tgz' -newer $S; else find . -name '*.done' -o -name '*.tgz'; fi ) > $L/.list
    if [ -s $L/.list ]; then ts=$(date -u +%m%dT%H%MZ); T=/tmp/claude-0/build_$ts.tar
      ( cd $L && tar cf $T -T .list ) && cp $T $PF/archive/ && sleep 10 && cmp $T $PF/archive/build_$ts.tar \
        && { mv $L/.new $S; rm -f $T; echo "$(date -u +%H:%MZ) archived $(wc -l < $L/.list) build_$ts.tar" >> $L/sup.log; } \
        || echo "$(date -u +%H:%MZ) ARCHIVE FAIL" >> $L/sup.log
    else mv $L/.new $S; fi
  fi
  sleep 300
done
