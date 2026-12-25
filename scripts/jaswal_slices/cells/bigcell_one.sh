#!/usr/bin/env bash
# One big cell (g4/bigcell/BIGCELL.tsv: OOM-killed on every try in a 15 GB container) on a machine with more memory.
# Puts the pack's slice modules (Tab, CellTab: as the sweep's prep_slice.sh left them, k16 already applied) and the
# piece's table module (gen_cells.py output) in the tree, each checked against the pack's SHA256SUMS, builds them, then
# runs the sweep's own build_cells.sh on the cell's dump extract (its rows + P/T/END only, so the cell list is this one
# cell), with the sweep's tiers (--eval, corner rule as tier 3) and its memory gate at MEMBUDGET.
# Writes OUT/<slice>_<piece>_<cell>.done (sha256 of the module that built) or .fail, plus the module and logs.
# usage: bigcell_one.sh PACK SLICE PIECE CELL OUT     (PACK = jaswal-sp4-data pc-transport/bigcell/)
set -u
PK=$1; SL=$2; PC=$3; C=$4; OUT=$5
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL
B=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL
K=${SL}_${PC}_$C; mkdir -p "$OUT/$K"; L=$OUT/$K
fail() { echo "$K FAIL: $*" | tee "$OUT/$K.fail"; exit 1; }
( cd "$PK" && sha256sum -c --quiet SHA256SUMS ) > "$L/sums.log" 2>&1 || fail "pack SHA256SUMS do not match ($L/sums.log)"
# engine pin: the tree's engine files are ENGINE_B byte for byte (the pack's check_engine.py + ENGINE_B.json)
eo=$(python3 -I "$PK/engine/check_engine.py" "$ROOT" 2>&1); set -- $eo
[ "${1:-}" = ENGINE_B_OK ] || fail "engine check: $eo"; EH=$2
# place a pack file at its tree path: absent -> copy; present -> must be byte-identical
put() { if [ -f "$2" ]; then cmp -s "$1" "$2" || fail "$2 differs from the pack's $1"; else mkdir -p "$(dirname "$2")"; cp "$1" "$2"; fi; }
put "$PK/slices/$SL/Tab.lean" "$DP/Tab.lean"; put "$PK/slices/$SL/CellTab.lean" "$DP/CellTab.lean"
put "$PK/tables/${SL}_$PC.lean" "$DP/Cells/$PC.lean"
for m in Data Tab CellTab "Cells.$PC"; do lake build "$B.$m" > "$L/build_$m.log" 2>&1 || fail "lake build $B.$m ($L/build_$m.log)"; done
D=$L/dump.tsv; gunzip -c "$PK/dumps/$K.dump.tsv.gz" > "$D" || fail "dump extract"
[ "$(awk -F'\t' '$2=="OK"{print $1}' "$D")" = "$C" ] || fail "dump extract does not hold exactly the cell $C"
TN=$(echo "${PC%%_*}" | tr T t)
SHARE=0 CORNERS=1 EVAL=1 MEMBUDGET=${MEMBUDGET:-17000} SLOTS=1 DONELIST= \
  bash scripts/jaswal_slices/cells/build_cells.sh "$D" "$SL" "$PC" "$TN" 1 "$L" > "$L/cells.out" 2>&1
f=$DP/Cells/${PC}_$C.lean
if grep -q "^$C PASS " "$L/cells.out" && [ -s "$L/$C.ok" ] && [ "$(cat "$L/$C.ok")" = "$(sha256sum "$f" | cut -c1-64)" ]; then
  cp "$f" "$L/"; printf '%s %s engine=%s\n' "$C" "$(cat "$L/$C.ok")" "$EH" > "$OUT/$K.done"; cat "$OUT/$K.done"
else fail "$(grep "^$C " "$L/cells.out" | tail -1) (log $L/$C.log)"; fi
