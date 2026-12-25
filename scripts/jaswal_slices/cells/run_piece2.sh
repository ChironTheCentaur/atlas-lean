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
if [ ! -f "$DP/Cells/$PC.lean" ]; then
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
[ -f "$R/done.tsv" ] && while read -r c h; do [ -n "$h" ] && echo "$h" > "$L/$c.ok"; done < "$R/done.tsv"
cp "$R/table.json" "$L/table.json"
# a restart keeps the earlier lines (their CPU counts in DONE) in cells.prev
[ -s "$R/cells.out" ] && cat "$R/cells.out" >> "$R/cells.prev"
DONELIST=$R/done.tsv scripts/jaswal_slices/cells/build_cells.sh "$D" "$SL" "$PC" "$TY" "$J" "$L" > "$R/cells.out" 2>&1
# CORNERS=0 (degree 16 until the corner thread has a rule): a cell failing tiers 1 and 2 is DEFERred, not tried at tier 3.
# If the deferred cells are the only ones not passing, each goes to the corner list (one line per cell, kept once) and
# the piece stops PARTIAL (exit 5): its passing cells stay, no piece module or gate until the corners are settled.
if grep -qv "PASS\|SKIP" "$R/cells.out"; then
  if ! grep -v "PASS\|SKIP" "$R/cells.out" | grep -qv "^[^ ]* DEFER"; then
    GL=${GENFAIL_LIST:-/mnt/project-files/board-1215-sidework/BB7-T2f/g4/corner-k16/GENFAIL.tsv}; mkdir -p "$(dirname "$GL")"
    grep "^[^ ]* DEFER" "$R/cells.out" | while read -r c _ fl bx tr; do
      st="GENFAIL tiers 1-2 (tier 3 not tried)"; [ "${tr:-}" = tier=3 ] && st="GENFAIL tier 3 (corner rule: ${TIER3:---Br 64 --Bp 80 --wextra 32 --Cm 32 --depth 60 --max-boxes 150000})"
      ( flock 8; [ -s "$GL" ] || printf 'slice\tpiece\tcell\tstatus\tboxes_failing\tboxes\twhen\tdump\n' > "$GL"
        grep -q "^$SL	$PC	$c	" "$GL" || printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$SL" "$PC" "$c" "$st" "${fl#fail=}" "${bx#boxes=}" "$(date -u +%FT%TZ)" "dumps/${SL}_${PC}_$c.dump.tsv.gz" >> "$GL" ) 8> "$GL.lock"
    done
    echo "PARTIAL: $(grep -c "^[^ ]* DEFER" "$R/cells.out") cells deferred to the corner list $GL"; exit 5
  fi
  echo "some cells FAILED:"; grep -v "PASS\|SKIP" "$R/cells.out"; exit 1; fi
echo "[$(date -u +%T)] piece + gate"
python3 -I scripts/jaswal_slices/cells/gen_piece.py "$D" "$DP/Pieces/$PC.lean" --slice "$SL" --piece "$PC" \
  --tname "$TY" --cls "$CLS" --branch "$BR" --combo "$CO" || exit 1
CELLS_JSON_ARGS="$DEP $REL $TY $BR $CO" scripts/jaswal_slices/cells/gate_piece.sh "$D" "$SL" "$PC" "$TY" "$L" "$R/GATE.md" | tail -1
