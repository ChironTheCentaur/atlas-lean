#!/bin/bash
# Disk allowance: pack the ir .c files of FINISHED cells into /home/user/w/irpack/<F>_<cell>.tgz and delete them.
# Lake rebuilds a module whose .c is missing, so before assembly run unpack_ir.sh (tar xzf each -C /).
I=/home/user/atlas-lean/.lake/build/ir/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2a/Triples
S=/home/user/w/state/cells-v2; O=/home/user/w/irpack; n=0
for F in ge le; do for d in $S/$F/*/; do for m in $d*.done; do [ -e "$m" ] || continue
  c=$(basename $m .done); base=K${c#T}; out=$O/${F}_$base.tgz
  rm -f $I/F27_20_$F/${base}_*.setup.json $I/F27_20_$F/${base}.setup.json   # lake does not rebuild without them (tested)
  [ -e $out ] && continue
  ls $I/F27_20_$F/${base}_*.c $I/F27_20_$F/${base}.c 2>/dev/null > /tmp/pk.list; [ -s /tmp/pk.list ] || continue
  tar czf $out.part -T /tmp/pk.list 2>/dev/null || { rm -f $out.part; echo "pack FAIL $base"; exit 1; }
  [ "$(tar tzf $out.part | wc -l)" = "$(wc -l < /tmp/pk.list)" ] || { rm -f $out.part; echo "pack COUNT FAIL $base"; exit 1; }
  mv $out.part $out; xargs rm -f < /tmp/pk.list; n=$((n+1))
done; done; done; echo "packed $n cells; free $(df -h / | tail -1 | awk '{print $4}')"
