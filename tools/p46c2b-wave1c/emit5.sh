#!/bin/bash
# Queue emitter for left_m9 t04-t09. Usage: emit4.sh WORKERS TAG:IDX[:DEPTH] ... (default depth 5; logs logs/<tag><ii>.d<depth>.log)
# Skips tiles with a DONE marker here; copies each passing tile's modules to tiles/<tag>/ at once.
H=/mnt/project-files/p46c2b-left-m9-2026-12-10; E=/home/user/emitlocal  # local: project mount hit ENOSPC 12-12 08:5xZ
TOOLS=/home/user/emitters/p46c2b_emitters; W=$1; shift
mkdir -p $E/logs $E/done
run1() { IFS=: read tag i d <<< "$1"; d=${d:-5}; ii=$(printf %02d $i)
  [ -f $E/done/$tag$ii ] && { echo "skip $tag$ii"; return; }
  o=$E/work/$tag$ii/Criticality; mkdir -p $o  # persistent: bundle resumes from complete leaf modules
  python3 -I $E/${RETRY:-retry_box.py} $TOOLS $H/certs $o $E/boxes_$tag.json $i $d > $E/logs/$tag$ii.d$d.log 2>&1
  if grep -q "'ok': True" $E/logs/$tag$ii.d$d.log && grep -q "^audit errors" $E/logs/$tag$ii.d$d.log; then
    mkdir -p $E/tiles/$tag && cp $o/*.lean $E/tiles/$tag/ && (cd $o && sha256sum *.lean) > $E/done/$tag$ii
    echo "PASS $tag$ii $(ls $o | wc -l) mods"
  else echo "FAIL $tag$ii"; fi; }
export -f run1; export H E TOOLS
printf '%s\n' "$@" | xargs -P $W -I{} bash -c 'run1 {}'
echo ALLDONE
