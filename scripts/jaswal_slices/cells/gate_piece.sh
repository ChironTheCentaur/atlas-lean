#!/usr/bin/env bash
# Gate for one piece of the cell-chart route (T2f G4b). Verdict from properties, not exit codes alone.
# usage: gate_piece.sh DUMP SLICE PIECE TNAME LOGDIR OUT.md
#  1. every cell of DUMP has LOGDIR/CID.ok equal to sha256 of its current module (checked on these bytes);
#  2. the piece module builds with no `error`, and `dep` / `piece` print only the standard axioms;
#  3. plants: the cell table with a corrupted Farkas multiplier and with a shrunk cell (gen_cells.py
#     --plant cert|cell) and the first cell with a flipped leaf and a raised field (gen_cellfex.py
#     --plant leaf|field, or leaf|xtot for small-form cells) must each FAIL to check.
set -u
DUMP=$1; SL=$2; PC=$3; TN=$4; LOG=$5; OUT=$6
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL
NS=D4Packing.CasePairs.T2f.$SL
S=$(mktemp -d); fail=0
{
echo "# Gate $SL $PC ($(date -u +%FT%TZ))"; echo
n=0; bad=0
for cid in $(awk -F'\t' '$2=="OK"{print $1}' "$DUMP"); do
  n=$((n+1)); f=$DP/Cells/${PC}_$cid.lean
  if [ ! -f "$LOG/$cid.ok" ] || [ "$(cat "$LOG/$cid.ok")" != "$(sha256sum "$f" | cut -c1-64)" ]; then bad=$((bad+1)); echo "- cell $cid: NOT BOUND"; fi
done
echo "1. cells bound to their checked bytes: $((n-bad))/$n"; [ $bad -eq 0 ] || fail=1
lake build "$MP.Pieces.$PC" > "$S/build.log" 2>&1; rc=$?
if [ $rc -eq 0 ] && ! grep -q "^error" "$S/build.log"; then echo "2a. piece module builds: PASS"; else echo "2a. piece module builds: FAIL"; fail=1; fi
printf 'import %s.Pieces.%s\n#print axioms %s.Pieces.%s.dep\n#print axioms %s.Pieces.%s.piece\n' "$MP" "$PC" "$NS" "$PC" "$NS" "$PC" > "$S/Ax.lean"
lake env lean "$S/Ax.lean" > "$S/ax.log" 2>&1
na=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$S/ax.log")
if [ "$na" = 2 ] && ! grep -q "sorryAx" "$S/ax.log"; then echo "2b. axioms dep, piece: standard (2/2)"; else echo "2b. axioms: FAIL"; cat "$S/ax.log"; fail=1; fi
if [ "${GATE_FULL:-1}" = 1 ]; then
echo "3. plants (each must be red):"
first=$(awk -F'\t' '$2=="OK"{print $1; exit}' "$DUMP")
# plants attack the form the piece's cells use: small form below degree 16 (a raised stored root net x_tot; a piece
# field is not stored there), stored form for degree-16 slices (a raised piece field); a flipped leaf in both
SMF=""; PLS="leaf field"
if [ "${SMALL:-1}" = 1 ] && ! echo "$SL" | grep -qE "^(${D16:-S2355|S2385|S2400|S2420|S2430|S2440})$"; then SMF="--small"; PLS="leaf xtot"; fi
for pl in $PLS; do
  python3 -I scripts/jaswal_slices/cells/gen_cellfex.py "$DUMP" "$first" "$S/P_$pl.lean" --mod "$MP.Cells.P_$pl" --slice "$SL" \
    --cells "$MP.Cells.$PC" --cellns "$NS.Cells.$PC" --tname "$TN" --plant $pl $SMF > /dev/null ||
  python3 -I scripts/jaswal_slices/cells/gen_cellfex.py "$DUMP" "$first" "$S/P_$pl.lean" --mod "$MP.Cells.P_$pl" --slice "$SL" \
    --cells "$MP.Cells.$PC" --cellns "$NS.Cells.$PC" --tname "$TN" --plant $pl $SMF --Br 44 --Bp 60 > /dev/null
  [ -s "$S/P_$pl.lean" ] || { echo "   - cell $first plant $pl: NOT GENERATED (BAD)"; fail=1; continue; }
  sed -i 's/^module$//; s/^public import/import/; s/^@\[expose\] public section$//' "$S/P_$pl.lean"
  lake env lean "$S/P_$pl.lean" > "$S/P_$pl.log" 2>&1
  if grep -q "error: Tactic .decide. failed\|error: (kernel)" "$S/P_$pl.log" && ! grep -qi "unknown\|import\|no such file" "$S/P_$pl.log"; then echo "   - cell $first plant $pl: RED (good)"; else echo "   - cell $first plant $pl: GREEN (BAD)"; fail=1; fi
done
if [ -n "${CELLS_JSON_ARGS:-}" ]; then
  for pl in cert cell; do
    python3 -I scripts/jaswal_slices/cells/gen_cells.py $CELLS_JSON_ARGS "$S/t_$pl.json" --lean "$S/T_$pl.lean" --ns "$NS.Cells.T_$pl" --mod "$MP.Cells.T_$pl" --plant $pl > /dev/null
    [ -s "$S/T_$pl.lean" ] || { echo "   - table plant $pl: NOT GENERATED (BAD)"; fail=1; continue; }
    sed -i 's/^module$//; s/^public import/import/; s/^@\[expose\] public section$//' "$S/T_$pl.lean"
    lake env lean "$S/T_$pl.lean" > "$S/T_$pl.log" 2>&1
    if grep -q "error: Tactic .decide. failed\|error: (kernel)" "$S/T_$pl.log" && ! grep -qi "unknown\|import\|no such file" "$S/T_$pl.log"; then echo "   - table plant $pl: RED (good)"; else echo "   - table plant $pl: GREEN (BAD)"; fail=1; fi
  done
else echo "   - table plants: NOT ATTACKED (set CELLS_JSON_ARGS)"; fail=1; fi
else echo "3. plants: NOT ATTACKED here (GATE_FULL=0; the checker is the one attacked on the full-gate piece of this slice)"; fi
echo; echo "sha256 piece module: $(sha256sum $DP/Pieces/$PC.lean | cut -c1-64)"
echo "sha256 cell table:   $(sha256sum $DP/Cells/$PC.lean | cut -c1-64)"
[ $fail -eq 0 ] && { [ "${GATE_FULL:-1}" = 1 ] && echo "VERDICT: PASS" || echo "VERDICT: PASS (bound + build + axioms; plants on the slice full-gate piece)"; } || echo "VERDICT: FAIL"
} | tee "$OUT"
