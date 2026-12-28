#!/usr/bin/env bash
# One floored/bent triple piece end to end (T2f G4b): cell table, dump, cell modules, piece module, gate.
# usage: run_piece.sh DEPOSIT SLICE_REL SLICE TYPE BRANCH COMBO J RUNS
#   e.g. run_piece.sh $DEP pairs/26-24/slice_2.275-2.30.json S2275 t001 1 000 3 $RUNS
# Restart-proof: every step is skipped when its output exists (table and dump in RUNS/<piece>/, each cell
# by its sha-bound .ok file); a restart repeats at most the cells in flight (each a few minutes).
set -u
DEP=$1; REL=$2; SL=$3; TY=$4; BR=$5; CO=$6; J=$7; RUNS=$8
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
TU=$(echo "$TY" | tr t T); PC=${TU}_b${BR}_k${CO}
MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL
NS=D4Packing.CasePairs.T2f.$SL
R=$RUNS/${SL}_$PC; mkdir -p "$R" "$DP/Cells" "$DP/Pieces" scratch
CLS=$(echo "${TY#t}" | sed 's/./&,/g; s/,$//')
echo "[$(date -u +%T)] $SL $PC: table"
# an empty table file (12-26, shard 3: written as 0 bytes while the disk was full, then "built" with no definitions and
# the dump failed) is regenerated, not reused; so is a table module left in the tree by an earlier build of this batch
# into another RUNS (12-28 pilot 2: no table.json in the new R, the share step did not run, wraps built as hosts):
# the table is reused only when this R holds the table.json it was generated with
if [ ! -s "$DP/Cells/$PC.lean" ] || [ ! -s "$R/table.json" ]; then
  python3 -I scripts/jaswal_slices/cells/gen_cells.py "$DEP" "$REL" "$TY" "$BR" "$CO" "$R/table.json" \
    --lean "$DP/Cells/$PC.lean" --ns "$NS.Cells.$PC" --mod "$MP.Cells.$PC" || exit 1
fi
lake build "$MP.Cells.$PC" > "$R/table.log" 2>&1 || { echo "table build FAILED"; exit 1; }
echo "[$(date -u +%T)] dump"
# the dump (hundreds of MB) stays on the local disk: Lean rewrites it in about 2 min after a restart
mkdir -p "${WORK:-/home/user/work}/cells"; D=${WORK:-/home/user/work}/cells/${SL}_$PC.tsv
if [ -s "$R/dump.tsv.gz" ] && [ ! -s "$D" ]; then gunzip -c "$R/dump.tsv.gz" > "$D"; fi
if ! tail -1 "$D" 2>/dev/null | grep -q '^END'; then
  sed -e "s/SLICE/$SL/g" -e "s/CELLSMOD/$MP.Cells.$PC/" -e "s/CELLSNS/$NS.Cells.$PC/g" -e "s/TNAME/$TY/" \
    scripts/jaswal_slices/cells/DumpCells.lean > "scratch/Dump_${SL}_$PC.lean"
  scripts/jaswal_slices/cells/k16.sh "$SL" "scratch/Dump_${SL}_$PC.lean" || { echo "dump k16 FAILED"; exit 1; }
  DUMP_OUT="$D" lake env lean --run "scratch/Dump_${SL}_$PC.lean" > "$R/dump.log" 2>&1
  tail -1 "$D" | grep -q '^END' || { echo "dump FAILED"; exit 1; }
fi
if awk -F'\t' '$2=="OK" && $4!="true"' "$D" | grep -q .; then echo "fOK false on a cell"; exit 1; fi
awk -F'\t' '$2=="OK"{print $1}' "$D" > "$R/cells.list"
echo "[$(date -u +%T)] cells ($(awk -F'\t' '$2=="OK"' "$D" | wc -l))"
# per-cell files (CID.ok/.json/.log/.gen, share/) stay on local disk in L; the project folder keeps one done list
# R/done.tsv (cid sha256, appended per passing cell) from which a restart restores L/CID.ok, and run_piece3 saves
# L as one R/cells.tgz when the piece is done (the project folder has a file-count limit)
# engine header: the done list's first line names the engine its cells were checked on; a list from another engine
# is refused (its .ok hashes certify modules built against other bytes)
if [ -n "${ENGINE_HASH:-}" ]; then
  if [ -s "$R/done.tsv" ]; then [ "$(head -1 "$R/done.tsv")" = "#engine=$ENGINE_HASH" ] || { echo "done list engine mismatch: $(head -1 "$R/done.tsv")"; exit 4; }
  else echo "#engine=$ENGINE_HASH" > "$R/done.tsv"; fi
fi
L=${WORK:-/home/user/work}/runs/${SL}_$PC; mkdir -p "$L"
for o in "$R"/e*_c*.ok; do [ -f "$o" ] || continue; c=$(basename "$o" .ok)       # loose files of older runs
  grep -q "^$c " "$R/done.tsv" 2>/dev/null || echo "$c $(cat "$o")" >> "$R/done.tsv"; done
for g in "$R"/e*_c*.json "$R"/e*_c*.log "$R"/e*_c*.gen "$R"/e*_c*.ok; do [ -f "$g" ] && mv -f "$g" "$L/"; done
[ -d "$R/share" ] && rm -rf "$R/share"
# built cells of an earlier container (ckpt_cells.sh, saved every 20 min by ckpt_loop.sh): restored when their .lean
# matches done.tsv, so build_cells.sh SKIPs them instead of rebuilding (lake replays them)
[ -s "$R/ckpt/index.tsv" ] && bash scripts/jaswal_slices/cells/ckpt_cells.sh restore "$R" "$ROOT" "$SL" "$PC"
# one done.tsv line per cell (12-28, batch 136: e11_c0 had 4 lines, its checkpointed source and 3 regenerations with
# the 78d0faf72ef heartbeat lines; the last line went into .ok, so every restored older cell was regenerated and rebuilt):
# a cell with several shas keeps the one whose built .lean is in the tree, else its last; then .ok from that line
if [ -f "$R/done.tsv" ]; then
  awk '/^#/{print; next} NF>=2{if(!($1 in s)){o[++n]=$1}; s[$1]=s[$1]" "$2} END{for(i=1;i<=n;i++) print o[i] s[o[i]]}' "$R/done.tsv" |
  while read -r c hs; do case $c in "#"*) echo "$c${hs:+ $hs}"; continue;; esac
    k=${hs##* }; f=$DP/Cells/${PC}_$c.lean
    if [ "$hs" != "$k" ] && [ -f "$f" ] && [ -f ".lake/build/lib/lean/$DP/Cells/${PC}_$c.olean" ]; then
      cur=$(sha256sum "$f" | cut -c1-64); case " $hs " in *" $cur "*) k=$cur;; esac; fi
    echo "$c $k"; done > "$R/done.tsv.one" && [ -s "$R/done.tsv.one" ] && mv "$R/done.tsv.one" "$R/done.tsv"
  while read -r c h; do case $c in "#"*) continue;; esac; [ -n "$h" ] && echo "$h" > "$L/$c.ok"; done < "$R/done.tsv"; fi
cp "$R/table.json" "$L/table.json"
# a restart keeps the earlier lines (their CPU counts in DONE) in cells.prev
[ -s "$R/cells.out" ] && cat "$R/cells.out" >> "$R/cells.prev"
DONELIST=$R/done.tsv scripts/jaswal_slices/cells/build_cells.sh "$D" "$SL" "$PC" "$TY" "$J" "$L" > "$R/cells.out" 2>&1
# cells with no result line (a worker killed mid-cell) get up to two more passes over just those cells
for pass in 2 3; do
  awk 'NR==FNR{if($1 ~ /^e[0-9]+_c[0-9]+$/) s[$1]=1; next} !($1 in s)' "$R/cells.out" "$R/cells.list" > "$L/missing.list"
  [ -s "$L/missing.list" ] || break
  echo "pass $pass: $(wc -l < "$L/missing.list") cells with no result" >> "$R/cells.prev"
  ONLY=$L/missing.list DONELIST=$R/done.tsv scripts/jaswal_slices/cells/build_cells.sh "$D" "$SL" "$PC" "$TY" "$J" "$L" >> "$R/cells.out" 2>&1
done
grep -vE '^xargs: |: line [0-9]+: +[0-9]+ Killed ' "$R/cells.out" > "$R/cells.out.t"; mv "$R/cells.out.t" "$R/cells.out"   # a killed worker's notice is not a cell
awk 'NR==FNR{if($1 ~ /^e[0-9]+_c[0-9]+$/) s[$1]=1; next} !($1 in s){print $1, "FAIL no result after 3 passes"}' "$R/cells.out" "$R/cells.list" >> "$R/cells.out"
# deferred cells go to their lists first, whatever else happened in the piece (a FAIL no longer drops them)
if grep -q "^[^ ]* DEFER" "$R/cells.out"; then scripts/jaswal_slices/cells/defer_cells.sh "$R/cells.out" "$SL" "$PC" || { echo "defer list write FAILED"; exit 8; }; fi
# CORNERS=0 (degree 16 until the corner thread has a rule): a cell failing tiers 1 and 2 is DEFERred, not tried at tier 3.
# If the deferred cells are the only ones not passing, each goes to the corner list (one line per cell, kept once) and
# the piece stops PARTIAL (exit 5): its passing cells stay, no piece module or gate until the corners are settled.
if grep -qv "PASS\|SKIP" "$R/cells.out"; then
  if ! grep -v "PASS\|SKIP" "$R/cells.out" | grep -qv "^[^ ]* DEFER"; then
    echo "PARTIAL: $(grep -c "^[^ ]* DEFER" "$R/cells.out") cells deferred (corner list or big-cell list)"; exit 5
  fi
  echo "some cells FAILED:"; grep -v "PASS\|SKIP" "$R/cells.out"; exit 1; fi
echo "[$(date -u +%T)] piece + gate"
python3 -I scripts/jaswal_slices/cells/gen_piece.py "$D" "$DP/Pieces/$PC.lean" --slice "$SL" --piece "$PC" \
  --tname "$TY" --cls "$CLS" --branch "$BR" --combo "$CO" || exit 1
CELLS_JSON_ARGS="$DEP $REL $TY $BR $CO" scripts/jaswal_slices/cells/gate_piece.sh "$D" "$SL" "$PC" "$TY" "$L" "$R/GATE.md" | tail -1
