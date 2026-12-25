#!/bin/bash
# One watchdog check: relaunch run_all.sh le if it is not running and has not finished.
if ! pgrep -f "run_all.sh le" >/dev/null && ! grep -q ALLDONE /home/user/w/run_all_le.log 2>/dev/null; then
  cd /home/user/w && nohup bash gen/run_all.sh le >> /home/user/w/run_all_le.log 2>&1 &
  echo "RELAUNCHED $(date -u +%H:%MZ)"
fi
if ! pgrep -f "run_rev.sh le" >/dev/null && ! grep -q REVDONE /home/user/w/run_rev_le.log 2>/dev/null; then
  cd /home/user/w && nohup bash gen/run_rev.sh le >> /home/user/w/run_rev_le.log 2>&1 &
  echo "relaunched run_rev"
fi
if ! pgrep -f "run_mid.sh le" >/dev/null && ! grep -q MIDDONE /home/user/w/run_mid_le.log 2>/dev/null; then
  cd /home/user/w && nohup bash gen/run_mid.sh le >> /home/user/w/run_mid_le.log 2>&1 &
  echo "relaunched run_mid"
fi
# DISABLED 09:10Z (project folder nearly full): [ -z "$(find /home/user/w/last_bundle -mmin -50 2>/dev/null)" ] && bash /home/user/w/gen/bundle.sh && bash /home/user/w/gen/inprog.sh /mnt/project-files/board-1215-sidework/BB7-T2a/c2720/inprog-owner.tgz
R=/home/user/w/state #/project-files/board-1215-sidework/BB7-T2a/c2720
echo "$(date -u +%H:%MZ) chunks=$(ls /home/user/w/dump-v2/le/*/ 2>/dev/null | grep -c "tsv.gz$") done=$(ls /home/user/w/state/cells-v2/le/*/*.done 2>/dev/null | wc -l) fail=$(ls /home/user/w/state/cells-v2/le/*/*.fail 2>/dev/null | wc -l) big=$(ls /home/user/w/state/cells-v2/le/*/*.big 2>/dev/null | wc -l) now=$(pgrep -af 'bin/lean' | grep -o '[A-Za-z0-9_]*\.lean' | head -1)"
# free disk: lake's per-module setup files of finished cells are not needed again (tested: no rebuild)
( cd /home/user/atlas-lean/.lake/build/ir/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2a/Triples/F27_20_le 2>/dev/null && for d in /home/user/w/state/cells-v2/le/*/*.done; do b=K$(basename $d .done | cut -c2-); rm -f ${b}.setup.json ${b}_*.setup.json; done )
for N in rev mid; do
  U=$(echo $N | tr a-z A-Z)
  if grep -q ${U}DONE /home/user/w/run_${N}_le.log 2>/dev/null && ! pgrep -f "run_help.sh $N" >/dev/null && ! grep -q HELPDONE$N /home/user/w/run_help_$N.log 2>/dev/null; then
    cd /home/user/w && nohup bash gen/run_help.sh $N >> /home/user/w/run_help_$N.log 2>&1 &
    echo "helper $N on 000"
  fi
done
# engine-B recompile runners (added 12-25): relaunch if dead and not finished
for R in a:"111 011" b:"001 000"; do n=${R%%:*}; ty=${R#*:}; ty=${ty//\"/}
  [ -f /home/user/w/recompile_$n.log ] || continue
  grep -q RECOMPILE_DONE /home/user/w/recompile_$n.log && continue
  pgrep -f "recompile.py $ty" >/dev/null || { nohup python3 -I /home/user/w/gen/recompile.py $ty >> /home/user/w/recompile_$n.log 2>&1 & echo "relaunched recompile $n"; }
done
echo "recompiled: $(grep -l 62beb2639fcabe59 /home/user/w/state/cells-v2/le/*/*.done 2>/dev/null | wc -l)"
# ge runner (added 12-25)
[ ! -f /home/user/w/PUSH_FAILED ] && [ -f /home/user/w/run_ge.log ] && ! grep -q GEDONE /home/user/w/run_ge.log && ! pgrep -f run_ge.sh >/dev/null && { nohup bash /home/user/w/gen/run_ge.sh >> /home/user/w/run_ge.log 2>&1 & echo "relaunched run_ge"; }
echo "ge: done=$(ls /home/user/w/state/cells-v2/ge/*/*.done 2>/dev/null | wc -l) fail=$(ls /home/user/w/state/cells-v2/ge/*/*.fail 2>/dev/null | wc -l) big=$(ls /home/user/w/state/cells-v2/ge/*/*.big 2>/dev/null | wc -l)"
[ ! -f /home/user/w/PUSH_FAILED ] && [ -f /home/user/w/run_ge2.log ] && ! grep -q GE2DONE /home/user/w/run_ge2.log && ! pgrep -f run_ge2.sh >/dev/null && { nohup bash /home/user/w/gen/run_ge2.sh >> /home/user/w/run_ge2.log 2>&1 & echo "relaunched run_ge2"; }
[ -z "$(find /home/user/w/last_push -mmin -30 2>/dev/null)" ] && bash /home/user/w/gen/push_state.sh && touch /home/user/w/last_push
bash /home/user/w/gen/pack_ir.sh
