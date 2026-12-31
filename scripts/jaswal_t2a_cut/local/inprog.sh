#!/bin/bash
# Save every in-progress cell (no .done yet, touched in the last 12 h) as ONE tar: its search result
# (split dir + stats json) and the lake outputs of the modules already built (lib + ir), so that after a lost
# container a restore + RESUME=1 rebuilds only the modules not yet built. Restore: tar xzf $DEST -C /
# usage: inprog.sh DEST.tgz
DEST=$1; L=/home/user/atlas-lean/.lake/build; LST=/home/user/w/inprog.list; : > $LST
for sd in $(find /home/user/w/cells -maxdepth 2 -type d -name 'split_K*' -mmin -720); do
  base=${sd##*/split_}; W=$(dirname $sd); FT=${W##*/}; F=${FT%_*}; T=${FT#*_}; cid=T${base#K}
  [ -f /home/user/w/state/cells-v2/$F/$T/$cid.done ] && continue
  echo $sd >> $LST; [ -f $W/$base.json ] && echo $W/$base.json >> $LST
  find $L/lib $L/ir -path "*/F27_20_$F/${base}_*" -o -path "*/F27_20_$F/${base}.*" 2>/dev/null | grep -v setup.json >> $LST
done
tar czf $DEST.part -P -T $LST && n1=$(wc -l < $LST) && mv $DEST.part $DEST && echo "inprog $(grep -c split_ $LST) cells $(tar tzf $DEST | wc -l) files"
