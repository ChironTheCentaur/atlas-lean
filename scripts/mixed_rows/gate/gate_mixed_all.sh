#!/usr/bin/env bash
# gate_mixed_all.sh OUTDIR -- one-shot strict gate for the Jaswal mixedA/mixedB fields (atlas-lean #1709).
# Run from the repository root of a checkout of #1709, AFTER the row build (stage_mixed_rows.sh + every row
# module built). Writes OUTDIR/VERDICT.txt (+ logs). Exits 0 only on GATE RESULT: PASS.
# Rules (as ku-magnetic-3d gatelib_strict): lake must be on PATH; the base build must exit 0 with no `error:`
# line; a plant counts only if the build exits nonzero (not 124/126/127) AND a Lean error is located in the
# file the plant edited (or the twin that checks it); a comment-only control must build green; every planted
# file is restored byte-identical. Checks:
#  B  staged bytes = scripts/mixed_rows/ROWS.SHA256SUMS
#  P  pin.py: JaswalHypotheses byte-identical to #1012 e01ffe0a3d, JaswalOpen = that minus mixedA/mixedB,
#     CheckDefs identical at HEAD / #1012 / #857 (needs those commits in the clone)
#  0  base: both test twins build (they pin `example : MixedACheck := Mixed.mixedACheck`, same for B, and
#     #guard_msgs on #print axioms = propext, Classical.choice, Quot.sound); no warnings in the 4 files
#  plants: sorry in each assembly; wrong statement in each twin; row swap in each assembly; control
#  S  stub: StubMixed.lean (rows as hypotheses) compiles, std axioms, 2 row-swap plants red
#  R  olean record (sha256 of every Mixed* olean the twins load)
set -u
OUT=$(realpath -m "${1:?usage: gate_mixed_all.sh OUTDIR}"); mkdir -p "$OUT"; exec > >(tee "$OUT/VERDICT.txt") 2>&1
FAIL=0; CAUGHT=0; PLANTS=0; fail(){ echo "GATE-FAIL: $*"; FAIL=1; }
command -v lake >/dev/null || { echo "GATE-FAIL: lake not on PATH"; echo "GATE RESULT: FAIL"; exit 1; }
R=MathlibExt/Geometry/SpherePackingDimensionFour/Reduction; TR=MathlibExtTest/Geometry/SpherePackingDimensionFour/Reduction
SA=$R/MixedA.lean; SB=$R/MixedB.lean; TA=$TR/MixedA.lean; TB=$TR/MixedB.lean; ALL="$SA $SB $TA $TB"
TGT="MathlibExtTest.Geometry.SpherePackingDimensionFour.Reduction.MixedA MathlibExtTest.Geometry.SpherePackingDimensionFour.Reduction.MixedB"
echo "gate_mixed_all.sh sha256 $(sha256sum "$0" | cut -c1-16)  HEAD $(git rev-parse HEAD)  $(date -u +%FT%TZ)"
echo "lean $(lake env lean --version | head -1)"
[ -z "$(git status --porcelain --untracked-files=no)" ] && echo "tracked tree clean: OK" || fail "tracked files modified: $(git status --porcelain --untracked-files=no | head -3)"
# B: staged bytes
bad=$(cd scripts/mixed_rows && while read -r h p; do case $p in Reduction/*) d=../../$R/${p#Reduction/};; Test/*) d=../../$TR/${p#Test/};; esac
  [ -f "$d" ] && [ "$(sha256sum < "$d" | cut -c1-64)" = "$h" ] || echo "$d"; done < ROWS.SHA256SUMS)
[ -z "$bad" ] && echo "B staged bytes = ROWS.SHA256SUMS ($(wc -l < scripts/mixed_rows/ROWS.SHA256SUMS) files): OK" || fail "staged bytes differ or missing: $(echo $bad | head -c 300)"
# P: statement pin
python3 scripts/mixed_rows/gate/pin.py . > "$OUT/pin.log" 2>&1 && echo "P $(tail -1 "$OUT/pin.log")" || { cat "$OUT/pin.log"; fail "pin"; }
H0=$(sha256sum $ALL)
build(){ lake build $TGT > "$1" 2>&1; }
# Refuse to start the heavy build: every row module must already be built (lake --no-build fails otherwise).
if lake build --no-build $TGT > "$OUT/nobuild.log" 2>&1; then echo "0 all row modules already built (lake --no-build): OK"
else fail "row modules not all built yet (lake --no-build failed; see nobuild.log); build them first, one per lake call"
  [ "${GATE_SELFTEST:-0}" = 1 ] || { echo "GATE RESULT: FAIL"; exit 1; }; fi
if [ "${GATE_SELFTEST:-0}" = 1 ]; then # exercise the plant machinery on a cheap module, then the stub section
  echo "SELFTEST MODE: not a verdict"; TGT=MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB32.Data; D=$R/MixedB32/Data.lean
  build "$OUT/st_base.log" && echo "selftest base green" || fail "selftest base"
fi
errloc(){ grep -oE "error: (\./)*($2):[0-9]+:[0-9]+:" "$1" | head -1; }
if [ "${GATE_SELFTEST:-0}" = 1 ]; then
  plant(){ PLANTS=$((PLANTS+1)); cp "$2" "$OUT/orig"
    python3 -c "import sys;p,o,n=sys.argv[1:];s=open(p).read();assert s.count(o)==1;open(p,'w').write(s.replace(o,n))" "$2" "$3" "$4" || { fail "PLANT $1 NOT APPLIED"; cp "$OUT/orig" "$2"; return; }
    build "$OUT/plant_$1.log"; r=$?; loc=$(errloc "$OUT/plant_$1.log" "$5")
    if [ $r != 0 ] && [ $r != 124 ] && [ $r != 126 ] && [ $r != 127 ] && [ -n "$loc" ]; then echo "PLANT $1: exit $r, ${loc} RED-OK"; CAUGHT=$((CAUGHT+1))
    else fail "PLANT $1: exit $r, no Lean error in $5 NOT-CAUGHT"; fi; cp "$OUT/orig" "$2"; }
  plant st_type $D "def d : ℕ := 10" "def d : ℕ := (10 : String)" "$D"
  plant st_wrongfile $D "def d : ℕ := 10" "def d : ℕ := (10 : String)" "$SA"   # must be NOT-CAUGHT (error is not in $SA)
  build "$OUT/st_rebuild.log" && echo "selftest rebuild green" || fail "selftest rebuild"
fi
# 0: base
[ "${GATE_SELFTEST:-0}" = 1 ] && SKIP_MAIN=1 || SKIP_MAIN=0
if [ $SKIP_MAIN = 0 ]; then
build "$OUT/base.log"; r=$?
if [ $r = 0 ] && ! grep -qE "^error|error: " "$OUT/base.log"; then echo "0 BASE both twins exit 0, no error lines: OK"
else fail "BASE exit $r: $(grep -m2 'error' "$OUT/base.log")"; echo "GATE RESULT: FAIL"; exit 1; fi
w=$(grep -E "warning: (\./)*($SA|$SB|$TA|$TB)" "$OUT/base.log" | head -3); [ -z "$w" ] && echo "0 no warnings in the 4 gate files: OK" || fail "warnings: $w"
for X in A B; do n=$(grep -c "depends on axioms" $TR/Mixed$X.lean); echo "0 twin $X carries $n #guard_msgs axiom pins"; [ "$n" -ge 1 ] || fail "twin $X has no axiom pin"; done
plant(){ # name file old new where-error-must-appear
  PLANTS=$((PLANTS+1)); cp "$2" "$OUT/orig"
  python3 -c "import sys;p,o,n=sys.argv[1:];s=open(p).read();assert s.count(o)==1;open(p,'w').write(s.replace(o,n))" "$2" "$3" "$4" \
    || { fail "PLANT $1 NOT APPLIED"; cp "$OUT/orig" "$2"; return; }
  build "$OUT/plant_$1.log"; r=$?; loc=$(errloc "$OUT/plant_$1.log" "$5")
  if [ $r != 0 ] && [ $r != 124 ] && [ $r != 126 ] && [ $r != 127 ] && [ -n "$loc" ]; then echo "PLANT $1: exit $r, ${loc} RED-OK"; CAUGHT=$((CAUGHT+1))
  else fail "PLANT $1: exit $r, no Lean error in $5 NOT-CAUGHT"; fi
  cp "$OUT/orig" "$2"; }
plant sorryA $SA "  · exact rowA_of (by norm_num [MixedA25.Rn, MixedA25.Rd]) MixedA25.tests MixedA25.c_bound" "  · sorry" "$SA|$TA"
plant sorryB $SB "  · exact rowB_of (by norm_num [MixedB30.Rn, MixedB30.Rd]) MixedB30.tests MixedB30.beta_le" "  · sorry" "$SB|$TB"
plant stmtA $TA "example : MixedACheck := Mixed.mixedACheck" "example : MixedBCheck := Mixed.mixedACheck" "$TA"
plant stmtB $TB "example : MixedBCheck := Mixed.mixedBCheck" "example : MixedACheck := Mixed.mixedBCheck" "$TB"
plant swapA $SA "MixedA25.Rd]) MixedA25.tests" "MixedA25.Rd]) MixedA26.tests" "$SA"
plant swapB $SB "MixedB30.Rd]) MixedB30.tests" "MixedB30.Rd]) MixedB31.tests" "$SB"
cp $SA "$OUT/orig"; printf '\n-- gate control: comment only\n' >> $SA; build "$OUT/control.log"; r=$?; cp "$OUT/orig" $SA
[ $r = 0 ] && echo "CONTROL comment appended to $SA builds GREEN: OK" || fail "CONTROL exit $r"
[ "$H0" = "$(sha256sum $ALL)" ] && echo "RESTORE 4 gate files byte-identical: OK" || fail "RESTORE"
build "$OUT/rebuild.log" && echo "rebuild after plants: exit 0" || fail "rebuild after plants"
fi
# S: stub
python3 scripts/mixed_rows/stub/gen_stub.py . > "$OUT/StubMixed.lean"
cmp -s "$OUT/StubMixed.lean" scripts/mixed_rows/stub/StubMixed.lean && echo "S regenerated stub = committed StubMixed.lean: OK" || fail "stub regen differs"
{ cat "$OUT/StubMixed.lean"; printf '\n#print axioms D4Packing.Reduction.StubA.mixedACheck_of_rows\n#print axioms D4Packing.Reduction.StubB.mixedBCheck_of_rows\n'; } > "$OUT/S1.lean"
lake env lean "$OUT/S1.lean" > "$OUT/stub.log" 2>&1; r=$?; nstd=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$OUT/stub.log")
[ $r = 0 ] && [ "$nstd" = 2 ] && ! grep -q "error" "$OUT/stub.log" && echo "S stub compiles, 2/2 std axioms: OK" || fail "stub rc=$r std=$nstd"
for p in "MixedA25.Rd]) h25|MixedA25.Rd]) h26" "MixedB30.Rd]) h30|MixedB30.Rd]) h31"; do PLANTS=$((PLANTS+1))
  python3 -c "import sys;o,n=sys.argv[2].split('|');s=open(sys.argv[1]).read();assert s.count(o)==1;open(sys.argv[3],'w').write(s.replace(o,n))" "$OUT/StubMixed.lean" "$p" "$OUT/SP.lean"
  lake env lean "$OUT/SP.lean" > "$OUT/stubplant.log" 2>&1; r=$?
  if [ $r = 1 ] && grep -q "SP.lean:[0-9]*:[0-9]*: error" "$OUT/stubplant.log"; then echo "PLANT stub '${p%%|*}' swapped: RED-OK"; CAUGHT=$((CAUGHT+1)); else fail "stub plant not caught (rc $r)"; fi; done
# R: olean record
find .lake/build/lib/lean/$R .lake/build/lib/lean/$TR -name '*.olean*' -path '*Mixed*' | sort | xargs sha256sum > "$OUT/OLEANS.sha256"
echo "R olean record: $(wc -l < "$OUT/OLEANS.sha256") files, sha256 $(sha256sum "$OUT/OLEANS.sha256" | cut -c1-16)"
echo "plants caught $CAUGHT of $PLANTS"
[ $FAIL = 0 ] && [ $CAUGHT = $PLANTS ] && { echo "GATE RESULT: PASS"; exit 0; } || { echo "GATE RESULT: FAIL"; exit 1; }
