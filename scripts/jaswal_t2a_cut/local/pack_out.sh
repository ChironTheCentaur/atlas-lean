#!/bin/bash
# Pack the BUILD OUTPUTS of finished cells, so another container can assemble rows without rebuilding them.
# usage: pack_out.sh FILE(le|ge) DEST_DIR [ENGINE_PREFIX=62beb2639fca]
# For each <T>/<cid>.done of FILE whose engine starts with ENGINE_PREFIX: one tar DEST/<T>/<cid>.tgz of every
# lib/lean and ir file of module K<cid>* (olean, ilean, trace, hashes, .c; never setup.json), .c files taken back from
# /home/user/w/irpack/<F>_<base>.tgz when pack_ir.sh moved them there. Tars over 90 MB are split into .tgz.pNN parts.
# Restore on the assembling side: cat parts | tar xzf - -C /home/user/atlas-lean, then
#   lake build <cell module> --no-build   must print "All targets up-to-date" (tested 12-26 on a round trip).
# Skips cells whose tar (or first part) already exists, and cids listed in the file $SKIPF. Exit 1 on any count mismatch.
set -u
F=$1; DEST=$2; EP=${3:-62beb2639fca}
A=/home/user/atlas-lean; R=.lake/build
L=$R/lib/lean/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2a/Triples/F27_20_$F
I=$R/ir/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2a/Triples/F27_20_$F
S=/home/user/w/state/cells-v2/$F; n=0
cd $A || exit 1
for m in $S/*/*.done; do
  grep -q "\"engine\": \"$EP" $m || continue
  T=$(basename $(dirname $m)); c=$(basename $m .done); base=K${c#T}; out=$DEST/$T/$c.tgz
  [ -e $out ] || [ -e $out.p00 ] && continue
  [ -n "${SKIPF:-}" ] && grep -qx "$c" $SKIPF && continue   # already shipped (push_out.sh passes the cids in HEAD)
  mkdir -p $DEST/$T
  ip=/home/user/w/irpack/${F}_$base.tgz
  [ -e $ip ] && tar xzf $ip -C /
  # only the modules of the record (an older split of the same cell may have left extra outputs)
  python3 -I -c "import json,sys; print('\n'.join(n[:-5] for n in json.load(open(sys.argv[1]))['sha']))" $m > /tmp/po.mods
  : > /tmp/po.list; while read mo; do ls $L/$mo.* $I/$mo.* 2>/dev/null | grep -v '\.setup\.json$' >> /tmp/po.list; done < /tmp/po.mods
  no=$(grep -c '\.olean$' /tmp/po.list); nc=$(grep -c '\.c$' /tmp/po.list)
  [ "$no" = 0 ] && { echo "skip $c: no outputs on this disk (built elsewhere)"; continue; }
  [ "$no" = "$(wc -l < /tmp/po.mods)" ] && [ "$no" = "$nc" ] || { echo "MISMATCH $c olean=$no c=$nc mods=$(wc -l < /tmp/po.mods)"; exit 1; }
  tar czf $out.part -T /tmp/po.list || { rm -f $out.part; echo "TAR FAIL $c"; exit 1; }
  [ "$(tar tzf $out.part | wc -l)" = "$(wc -l < /tmp/po.list)" ] || { rm -f $out.part; echo "COUNT FAIL $c"; exit 1; }
  if [ $(stat -c %s $out.part) -gt 94000000 ]; then split -b 90M -d $out.part $out.p; rm -f $out.part; else mv $out.part $out; fi
  [ -e $ip ] && grep '\.c$' /tmp/po.list | xargs rm -f   # keep the disk as pack_ir.sh left it
  n=$((n+1))
done
echo "packed $n cells into $DEST"
