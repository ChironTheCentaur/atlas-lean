#!/usr/bin/env bash
# Gate for one piece of the cell-chart route (T2f G4b). Verdict from properties, not exit codes alone.
# usage: gate_piece.sh DUMP SLICE PIECE TNAME LOGDIR OUT.md
#  1. every cell of DUMP has LOGDIR/CID.ok equal to sha256 of its current module (checked on these bytes);
#  2. the piece module builds with no `error`, and `dep` / `piece` print only the standard axioms;
#  3. plants: the cell table with a corrupted Farkas multiplier and with a shrunk cell (gen_cells.py
#     --plant cert|cell) and the first cell with a flipped leaf and a raised field (gen_cellfex.py
#     --plant leaf|field, leaf|xtot for small-form cells, leaf + raised evalNat% root and piece nets for --eval cells)
#     must each FAIL to check.
set -u
DUMP=$1; SL=$2; PC=$3; TN=$4; LOG=$5; OUT=$6
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL
DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL
NS=D4Packing.CasePairs.T2f.$SL
S=$(mktemp -d); fail=0
# a lean killed for memory (often a bystander of another build's cgroup kill, 12-26 03:07Z helper 8 batch 193) says
# nothing about the piece: run it again, up to 3 times, a minute apart. The log is rewritten on each try.
kl() { local t r; for t in 1 2 3; do "${@:2}" > "$1" 2>&1; r=$?
    { [ $r -ge 128 ] || grep -qE "signal 9|exit code 137|Killed" "$1"; } || return $r
    echo "($(date -u +%T) killed: ${*:2}, try $t)" >&2; sleep "${KL_WAIT:-60}"; done; return $r; }
{
echo "# Gate $SL $PC ($(date -u +%FT%TZ))"; echo
n=0; bad=0
for cid in $(awk -F'\t' '$2=="OK"{print $1}' "$DUMP"); do
  n=$((n+1)); f=$DP/Cells/${PC}_$cid.lean
  if [ ! -f "$LOG/$cid.ok" ] || [ "$(cat "$LOG/$cid.ok")" != "$(sha256sum "$f" | cut -c1-64)" ]; then bad=$((bad+1)); echo "- cell $cid: NOT BOUND"; fi
done
echo "1. cells bound to their checked bytes: $((n-bad))/$n"; [ $bad -eq 0 ] || fail=1
# split cells' part modules first, one lean at a time (12-28, batch 136: lake built 4 parts of two split cells two at
# a time at 6-7 GB each and both were killed in a 15 GB box); a part that is built is a quick replay
for pf in $(ls "$DP"/Cells/"${PC}"_e*_[DPR]*.lean 2>/dev/null | grep -v '_P[0-9]*C[0-9]' | sort); do
  pm=$(basename "$pf" .lean); kl "$S/part_$pm.log" lake build "$MP.Cells.$pm" || echo "($(date -u +%T) part $pm did not build alone; the piece build below retries it)" >&2; done
kl "$S/build.log" lake build "$MP.Pieces.$PC"; rc=$?
if [ $rc -eq 0 ] && ! grep -q "^error" "$S/build.log"; then echo "2a. piece module builds: PASS"; else echo "2a. piece module builds: FAIL"; fail=1; fi
printf 'import %s.Pieces.%s\n#print axioms %s.Pieces.%s.dep\n#print axioms %s.Pieces.%s.piece\n' "$MP" "$PC" "$NS" "$PC" "$NS" "$PC" > "$S/Ax.lean"
kl "$S/ax.log" lake env lean "$S/Ax.lean"
na=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$S/ax.log")
if [ "$na" = 2 ] && ! grep -q "sorryAx" "$S/ax.log"; then echo "2b. axioms dep, piece: standard (2/2)"; else echo "2b. axioms: FAIL"; cat "$S/ax.log"; fail=1; fi
if [ "${GATE_FULL:-1}" = 1 ]; then
echo "3. plants (each must be red):"
first=$(awk -F'\t' '$2=="OK"{print $1; exit}' "$DUMP")
# plants attack the form the piece's cells use. --eval (default, EVAL=1): a flipped leaf, the root net and the first
# piece net each raised by one inside its evalNat% term; built as real modules (evalNat% needs `module` and meta
# imports), red = the build fails on a kernel or `decide` error with no unknown identifier. Otherwise: small form
# (leaf, xtot) below degree 16, stored form (leaf, field) for degree 16.
if [ "${EVAL:-1}" = 1 ]; then
for pl in leaf xtot x0; do
  m=ZP_${PC}_$pl; f=$DP/Cells/$m.lean; pa=""; [ $pl = leaf ] && pa="--plant leaf"
  python3 -I scripts/jaswal_slices/cells/gen_cellfex.py "$DUMP" "$first" "$f" --mod "$MP.Cells.$m" --slice "$SL" \
    --cells "$MP.Cells.$PC" --cellns "$NS.Cells.$PC" --tname "$TN" --eval $pa > /dev/null ||
  python3 -I scripts/jaswal_slices/cells/gen_cellfex.py "$DUMP" "$first" "$f" --mod "$MP.Cells.$m" --slice "$SL" \
    --cells "$MP.Cells.$PC" --cellns "$NS.Cells.$PC" --tname "$TN" --eval $pa --Br 44 --Bp 60 > /dev/null
  [ -s "$f" ] || { echo "   - cell $first plant $pl: NOT GENERATED (BAD)"; fail=1; continue; }
  scripts/jaswal_slices/cells/k16.sh "$SL" "$f" || { echo "   - cell $first plant $pl: K16 NOT APPLIED (BAD)"; fail=1; rm -f "$f"; continue; }
  case $pl in
    xtot) sed -i 's/^\(private def x_tot : ℕ :=\)$/\1 PLANTXTOT/' "$f"; sed -i '/PLANTXTOT$/{N;s/ PLANTXTOT\n  evalNat% (\(.*\))$/\n  evalNat% ((\1) + 1)/}' "$f";;
    x0) sed -i '/^private def x_0 : ℕ :=$/{N;s/\n  evalNat% (\(.*\))$/\n  evalNat% ((\1) + 1)/}' "$f";;
  esac
  if [ $pl != leaf ] && [ "$(grep -c ') + 1)$' "$f")" != 1 ]; then echo "   - cell $first plant $pl: EDIT NOT APPLIED (BAD)"; fail=1; rm -f "$f"; continue; fi
  kl "$S/P_$pl.log" lake build "$MP.Cells.$m"
  if grep -q "(kernel)\|Tactic .decide." "$S/P_$pl.log" && ! grep -q "Build completed successfully" "$S/P_$pl.log" && ! grep -qi "unknown" "$S/P_$pl.log"; then echo "   - cell $first plant $pl: RED (good)"; else echo "   - cell $first plant $pl: GREEN (BAD)"; fail=1; fi
  cp "$f" "$S/P_$pl.lean"; rm -f "$f" .lake/build/lib/lean/$DP/Cells/$m.* .lake/build/ir/$DP/Cells/$m.*
done
else
SMF=""; PLS="leaf field"
if [ "${SMALL:-1}" = 1 ] && ! echo "$SL" | grep -qE "^(${D16:-S2355|S2385|S2400|S2420|S2430|S2440})$"; then SMF="--small"; PLS="leaf xtot"; fi
for pl in $PLS; do
  python3 -I scripts/jaswal_slices/cells/gen_cellfex.py "$DUMP" "$first" "$S/P_$pl.lean" --mod "$MP.Cells.P_$pl" --slice "$SL" \
    --cells "$MP.Cells.$PC" --cellns "$NS.Cells.$PC" --tname "$TN" --plant $pl $SMF > /dev/null ||
  python3 -I scripts/jaswal_slices/cells/gen_cellfex.py "$DUMP" "$first" "$S/P_$pl.lean" --mod "$MP.Cells.P_$pl" --slice "$SL" \
    --cells "$MP.Cells.$PC" --cellns "$NS.Cells.$PC" --tname "$TN" --plant $pl $SMF --Br 44 --Bp 60 > /dev/null
  [ -s "$S/P_$pl.lean" ] || { echo "   - cell $first plant $pl: NOT GENERATED (BAD)"; fail=1; continue; }
  sed -i 's/^module$//; s/^public import/import/; s/^@\[expose\] public section$//' "$S/P_$pl.lean"
  kl "$S/P_$pl.log" lake env lean "$S/P_$pl.lean"
  if grep -q "error: Tactic .decide. failed\|error: (kernel)" "$S/P_$pl.log" && ! grep -qi "unknown\|import\|no such file" "$S/P_$pl.log"; then echo "   - cell $first plant $pl: RED (good)"; else echo "   - cell $first plant $pl: GREEN (BAD)"; fail=1; fi
done
fi
if [ -n "${CELLS_JSON_ARGS:-}" ]; then
  for pl in cert cell; do
    python3 -I scripts/jaswal_slices/cells/gen_cells.py $CELLS_JSON_ARGS "$S/t_$pl.json" --lean "$S/T_$pl.lean" --ns "$NS.Cells.T_$pl" --mod "$MP.Cells.T_$pl" --plant $pl > /dev/null
    [ -s "$S/T_$pl.lean" ] || { echo "   - table plant $pl: NOT GENERATED (BAD)"; fail=1; continue; }
    sed -i 's/^module$//; s/^public import/import/; s/^@\[expose\] public section$//' "$S/T_$pl.lean"
    kl "$S/T_$pl.log" lake env lean "$S/T_$pl.lean"
    if grep -q "error: Tactic .decide. failed\|error: (kernel)" "$S/T_$pl.log" && ! grep -qi "unknown\|import\|no such file" "$S/T_$pl.log"; then echo "   - table plant $pl: RED (good)"; else echo "   - table plant $pl: GREEN (BAD)"; fail=1; fi
  done
else echo "   - table plants: NOT ATTACKED (set CELLS_JSON_ARGS)"; fail=1; fi
else echo "3. plants: NOT ATTACKED here (GATE_FULL=0; the checker is the one attacked on the full-gate piece of this slice)"; fi
echo; echo "sha256 piece module: $(sha256sum $DP/Pieces/$PC.lean | cut -c1-64)"
echo "sha256 cell table:   $(sha256sum $DP/Cells/$PC.lean | cut -c1-64)"
[ $fail -eq 0 ] && { [ "${GATE_FULL:-1}" = 1 ] && echo "VERDICT: PASS" || echo "VERDICT: PASS (bound + build + axioms; plants on the slice full-gate piece)"; } || echo "VERDICT: FAIL"
} | tee "$OUT"
