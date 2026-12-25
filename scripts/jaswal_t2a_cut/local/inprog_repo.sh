#!/bin/bash
# Per unfinished cell, one tar (search result + built module outputs) into the results repo c2720/inprog/;
# tars of cells now done are removed. push_state.sh pushes them. Restore: tar xzf <cell>.tgz -C /
R=/home/user/jaswal-sp4-data/c2720/inprog; mkdir -p $R; L=/home/user/atlas-lean/.lake/build; keep=""
for sd in $(find /home/user/w/cells -maxdepth 2 -type d -name 'split_K*' -mmin -720); do
  base=${sd##*/split_}; W=$(dirname $sd); FT=${W##*/}; F=${FT%_*}; T=${FT#*_}; cid=T${base#K}
  [ -f /home/user/w/state/cells-v2/$F/$T/$cid.done ] && continue
  { echo $sd; [ -f $W/$base.json ] && echo $W/$base.json
    find $L/lib $L/ir \( -path "*/F27_20_$F/${base}_*" -o -path "*/F27_20_$F/${base}.*" \) 2>/dev/null | grep -v setup.json; } > /tmp/ip_$base.list
  tar czf $R/${F}_$base.tgz.part -T /tmp/ip_$base.list 2>/dev/null && mv $R/${F}_$base.tgz.part $R/${F}_$base.tgz && [ $(stat -c%s $R/${F}_$base.tgz) -gt 94000000 ] && split -b 90M -d $R/${F}_$base.tgz $R/${F}_$base.tgz.p && rm $R/${F}_$base.tgz
  keep="$keep ${F}_$base.tgz"
done
for f in $R/*.tgz*; do [ -e "$f" ] || continue; g=${f##*/}; g=${g%%.tgz*}.tgz; case " $keep " in *" $g "*) ;; *) rm -f "$f";; esac; done
echo "inprog: $(ls $R | wc -l) cells, $(du -sh $R | cut -f1)"
