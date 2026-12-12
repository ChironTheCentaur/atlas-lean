#!/bin/bash
# Queue emitter for left_m9 t04-t09. Usage: emit.sh WORKERS TAG:IDX ...  (TAG e.g. t04, IDX 0-7)
# Skips tiles with a DONE marker here; copies each passing tile's modules to tiles/<tag>/ at once.
H=/mnt/project-files/p46c2b-left-m9-2026-12-10; E=$H/emit-t04-t09
TOOLS=/home/user/emitters/p46c2b_emitters; W=$1; shift
mkdir -p $E/logs $E/done
run1() { tag=${1%%:*}; i=${1##*:}; ii=$(printf %02d $i)
  [ -f $E/done/$tag$ii ] && { echo "skip $tag$ii"; return; }
  o=/home/user/emitout/$tag$ii/Criticality; rm -rf $o; mkdir -p $o
  python3 -I $E/retry_box.py $TOOLS $H/certs $o $E/boxes_$tag.json $i 5 > $E/logs/$tag$ii.log 2>&1
  if grep -q "'ok': True" $E/logs/$tag$ii.log && grep -q "^audit errors" $E/logs/$tag$ii.log; then
    mkdir -p $H/tiles/$tag && cp $o/*.lean $H/tiles/$tag/ && (cd $o && sha256sum *.lean) > $E/done/$tag$ii
    echo "PASS $tag$ii $(ls $o | wc -l) mods"
  else echo "FAIL $tag$ii"; fi; }
export -f run1; export H E TOOLS
printf '%s\n' "$@" | xargs -P $W -I{} bash -c 'run1 {}'
echo ALLDONE
