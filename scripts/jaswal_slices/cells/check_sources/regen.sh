#!/usr/bin/env bash
# regen.sh KITTREE DUMP CELLS_OUT OUTDIR SL PC TY: regenerate every cell .lean of one shipped batch as build_cells.sh one_()/wrap()
# would (gen_cellfex.py with the cell's tier/form flags from cells.out, gen_wrap.py for tier=wrap, then k16.sh), into OUTDIR/<repo path>.
# Split cells (split=N in cells.out) are reported SPLIT-NOT-REGENERATED, never silently skipped.
set -u; K=$1; D=$2; CO=$3; O=$4; SL=$5; PC=$6; TY=$7
MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL.Cells
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL/Cells
NS=D4Packing.CasePairs.T2f.$SL.Cells.$PC; mkdir -p "$O/$DP" "$O/log"; cd "$K" || exit 2
memok() { while [ "$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)" -lt 5000 ]; do sleep 10; done; }
n=0; bad=0
while read -r cid st rest; do
  [ "$st" = PASS ] || { echo "$cid not PASS in cells.out ($st): NOT REGENERATED"; bad=1; continue; }
  f=$O/$DP/${PC}_$cid.lean; tier=$(echo "$rest" | grep -oP 'tier=\K\S+'); form=$(echo "$rest" | grep -oP 'form=\K\S+')
  case "$rest" in *split=*) echo "$cid SPLIT-NOT-REGENERATED"; bad=1; continue;; esac
  memok
  if [ "$tier" = wrap ]; then host=$(echo "$rest" | grep -oP 'host=\K\S+')
    python3 -I scripts/jaswal_slices/cells/gen_wrap.py "$f" --mod "$MP.${PC}_$cid" --slice "$SL" --cells "$MP.$PC" --cellns "$NS" --tname "$TY" --cid "$cid" --host "$host" > "$O/log/$cid.gen" 2>&1 || { echo "$cid GENFAIL wrap"; bad=1; continue; }
    scripts/jaswal_slices/cells/k16.sh "$SL" --wrap "$f" > "$O/log/$cid.k16" 2>&1 || { echo "$cid GENFAIL k16"; bad=1; continue; }
  else
    G="python3 -I scripts/jaswal_slices/cells/gen_cellfex.py $D $cid $f --mod $MP.${PC}_$cid --slice $SL --cells $MP.$PC --cellns $NS --tname $TY --stats $O/log/$cid.json"
    case "$form" in eval) G="$G --eval";; small) G="$G --small";; stored) ;; *) echo "$cid unknown form=$form"; bad=1; continue;; esac
    case "$tier" in 1) A="--max-boxes 2500";; 2) A="--Br 44 --Bp 60";; 3) A="--Br 64 --Bp 80 --wextra 32 --Cm 32 --depth 60 --max-boxes 150000";; *) echo "$cid unknown tier=$tier"; bad=1; continue;; esac
    nice -n 10 $G $A > "$O/log/$cid.gen" 2>&1 || { echo "$cid GENFAIL tier=$tier"; bad=1; continue; }
    scripts/jaswal_slices/cells/k16.sh "$SL" "$f" > "$O/log/$cid.k16" 2>&1 || { echo "$cid GENFAIL k16"; bad=1; continue; }
  fi; n=$((n+1))
done < <(grep -E '^e[0-9]+_c[0-9]+ ' "$CO")
echo "regenerated $n cells, bad=$bad"; exit $bad
