#!/bin/bash
# ra_mocktest.sh : route A scripts on a toy world (core Lean only, seconds): two slices SA, SB, one piece each (their
# oleans packed as batch tars with MANIFEST, done.tsv, OLEAN.SHA256SUMS, and a shared Tab module in both), a Join per
# slice importing its piece, and Final importing both Joins. Lake's role is played by lean -o into ATLAS_LIB.
# Pristine must PASS; each plant must FAIL at its own step. Prints one line per case and MOCKTEST PASS/FAIL last.
set -u
HERE=$(cd "$(dirname "$0")" && pwd); M=${1:-$(mktemp -d)}; rm -rf "$M"; mkdir -p "$M"; cd "$M"
TC=$(lean --version); export TC RA_PFX=Mk/Slices/
T=$M/tree; AL=$T/.lake/build/lib/lean; mkdir -p $T/Mk/Slices/SA $T/Mk/Slices/SB $AL/Mk
git -C $T init -q
w() { mkdir -p "$(dirname "$1")"; cat > "$1"; }
w $T/Mk/Base.lean <<'E'
module
public section
theorem Mk.base : 1 + 1 = 2 := by decide
E
for S in SA SB; do
w $T/Mk/Slices/$S/Join.lean <<E
module
public import Mk.Slices.$S.Pieces.T001_b0_k000
public section
theorem Mk.$S.Join.row : 2 + 2 = 4 := Mk.$S.Pieces.p
E
done
w $T/Mk/Final.lean <<'E'
module
public import Mk.Slices.SA.Join
public import Mk.Slices.SB.Join
public section
theorem Mk.final : (2 + 2 = 4) ∧ (2 + 2 = 4) := ⟨Mk.SA.Join.row, Mk.SB.Join.row⟩
E
git -C $T add -A; git -C $T -c user.email=m@m -c user.name=m commit -qm mock
printf '#!/bin/bash\ncd %s; for m in "$@"; do p=$(echo $m | tr . /); mkdir -p %s/$(dirname $p); LEAN_PATH=%s lean -R . -o %s/$p.olean $p.lean || exit 1; done\n' $T $AL $AL $AL > $M/build.sh; chmod +x $M/build.sh
$M/build.sh Mk.Base || exit 1
# batch tars, built in a scratch tree against the Lake lib
mk_tar() {  # mk_tar S OUT.tgz [engine] [toolchain] [tabtext]
  local S=$1 o=$2 eng=${3:-E0} tc=${4:-$TC} tab=${5:-1} X; X=$(mktemp -d)
  mkdir -p $X/src/Mk/Slices/$S/Pieces $X/src/Mk/Shared $X/lib/Mk; cp -as $AL/. $X/lib/
  printf 'module\npublic section\ntheorem Mk.Shared.tab : %s = %s := rfl\n' $tab $tab > $X/src/Mk/Shared/Tab.lean
  printf 'module\npublic import Mk.Base\npublic import Mk.Shared.Tab\npublic section\ntheorem Mk.%s.Pieces.p : 2 + 2 = 4 := by decide\n' $S > $X/src/Mk/Slices/$S/Pieces/T001_b0_k000.lean
  (cd $X/src && mkdir -p $X/lib/Mk/Shared $X/lib/Mk/Slices/$S/Pieces && LEAN_PATH=$X/lib lean -R . -o $X/lib/Mk/Shared/Tab.olean Mk/Shared/Tab.lean &&
    LEAN_PATH=$X/lib lean -R . -o $X/lib/Mk/Slices/$S/Pieces/T001_b0_k000.olean Mk/Slices/$S/Pieces/T001_b0_k000.lean) || return 1
  mkdir -p $X/t; (cd $X/lib && find Mk/Shared Mk/Slices -type f \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' \) | while read -r f; do mkdir -p $X/t/$(dirname $f); cp $f $X/t/$f; done)
  (cd $X/t && find . -type f | sed 's|^\./||' | sort | xargs sha256sum > ../sums && mv ../sums OLEAN.SHA256SUMS)
  printf 'batch %s_T001_b0_k000\nkit mockkit\ntree mockkit\ntoolchain %s\n' $S "$tc" > $X/t/MANIFEST
  printf '#engine=%s\n%s' $eng "${DONE_EXTRA:-}" > $X/t/done.tsv
  [ "${GATE_TXT-VERDICT: PASS}" != none ] && printf '# Gate\n%s\n' "${GATE_TXT-VERDICT: PASS}" > $X/t/GATE.md
  [ -n "${CORRUPT:-}" ] && printf 'X' | dd of=$X/t/Mk/Slices/$S/Pieces/T001_b0_k000.olean bs=1 seek=200 conv=notrunc 2>/dev/null
  (cd $X/t && tar czf $o .); rm -rf $X; }
mk_tar SA $M/SA.tgz; mk_tar SB $M/SB.tgz
printf 'SA_T001_b0_k000\nSB_T001_b0_k000\n' > $M/need.txt
lst() { for S in SA SB; do f=${1:-}; t=$M/$S.tgz; [ "$f" = "nosha$S" ] && { echo "${S}_T001_b0_k000 - $t"; continue; }
  [ "$f" = "drop$S" ] && continue; [ -n "${2:-}" ] && [ "$S" = SB ] && t=$2; echo "${S}_T001_b0_k000 $(sha256sum < $t | cut -c1-64) $t"; done; }
printf 'print("ENGINE_B_OK E0")\n' > $M/engine_ok.py
printf 'Mk.Slices.SA.Join\nMk.Slices.SB.Join\nMk.Final\n' > $M/chain.txt
export ATLAS_LIB=$AL LP_ALL=$AL BUILD=$M/build.sh ENGINE_CHECK=$M/engine_ok.py AXIOMS=NONE
res=0
case_() {  # case_ NAME EXPECT(PASS|FAIL) WANTSTEP(which step must FAIL, or -) -- command...
  local n=$1 e=$2 ws=$3; shift 3; local out; out=$("$@" 2>&1); local rc=$?
  local v=FAIL; [ $rc = 0 ] && v=PASS
  local ok=1; [ "$v" = "$e" ] || ok=0
  [ "$ws" != - ] && ! echo "$out" | grep -q "$ws" && ok=0
  [ $ok = 1 ] && echo "ok   $n: $v $( [ "$ws" != - ] && echo "($ws)")" || { echo "BAD  $n: got $v, want $e $ws"; echo "$out" | tail -12 | sed 's/^/     /'; res=1; }; }
stage() { rm -rf $M/root; lst "$@" > $M/list.txt; python3 -I $HERE/ra_stage.py $M/list.txt $M/root --need $M/need.txt --toolchain "$TC" --engine E0; }
check() { rm -rf $M/out; bash $HERE/ra_check.sh $T $M/root $M/out $M/chain.txt Mk.final; }
case_ "stage pristine" PASS - stage
case_ "check pristine" PASS - check
cp $M/out/ROUTEA_RESULT.md $M/pristine_result.md
case_ "check several theorems" PASS "axioms of 3 theorems" bash -c "rm -rf $M/out; bash $HERE/ra_check.sh $T $M/root $M/out $M/chain.txt Mk.SA.Join.row,Mk.SB.Join.row,Mk.final"
case_ "plant sorry, several theorems" FAIL "STEP 6 FAIL" env PLANT=sorry PLANT_SED='s/Mk\.SB\.Join\.row/sorry/' bash -c "rm -rf $M/out; bash $HERE/ra_check.sh $T $M/root $M/out $M/chain.txt Mk.SA.Join.row,Mk.final"
case_ "plant sorry (row SB := sorry)" FAIL "STEP 6 FAIL" env PLANT=sorry PLANT_SED='s/Mk\.SB\.Join\.row/sorry/' bash -c "rm -rf $M/out; bash $HERE/ra_check.sh $T $M/root $M/out $M/chain.txt Mk.final"
case_ "plant kernel (False, kernel check skipped): step 6 still PASS" FAIL "STEP 6 PASS" env PLANT=kernel bash -c "rm -rf $M/out; bash $HERE/ra_check.sh $T $M/root $M/out $M/chain.txt Mk.final"
case_ "plant kernel: step 7 FAIL" FAIL "STEP 7 FAIL" env PLANT=kernel bash -c "rm -rf $M/out; bash $HERE/ra_check.sh $T $M/root $M/out $M/chain.txt Mk.final"
case_ "plant engine mismatch (tree)" FAIL "STEP 1 FAIL" env ENGINE_CHECK=$M/nonexist.py bash -c "rm -rf $M/out; bash $HERE/ra_check.sh $T $M/root $M/out $M/chain.txt Mk.final"
case_ "plant toolchain (check)" FAIL "STEP 2 FAIL" env TC="Lean (version 4.35.0)" bash -c "rm -rf $M/out; bash $HERE/ra_check.sh $T $M/root $M/out $M/chain.txt Mk.final"
f=$(awk '/Pieces/{print $2; exit}' $M/root/ROUTEA.SHA256SUMS); cp $M/root/$f $M/keep; printf 'Y' | dd of=$M/root/$f bs=1 seek=100 conv=notrunc 2>/dev/null
case_ "plant staged byte changed after staging" FAIL "STEP 3 FAIL" check
cp $M/keep $M/root/$f
mkdir -p $AL/Mk/Shared; cp $M/root/Mk/Shared/Tab.olean $AL/Mk/Shared/Tab.olean
case_ "plant overlap (staged module also in Lake lib)" FAIL "STEP 3 FAIL" check
rm -f $AL/Mk/Shared/Tab.olean
mv $AL/Mk/Base.olean $M/base.keep
case_ "plant missing import, no build" FAIL "STEP 4 FAIL" env BUILD=false bash -c "rm -rf $M/out; bash $HERE/ra_check.sh $T $M/root $M/out $M/chain.txt Mk.final"
case_ "missing import, built by BUILD" PASS "STEP 4 PASS" check
[ -e $AL/Mk/Base.olean ] || mv $M/base.keep $AL/Mk/Base.olean
case_ "plant axioms set differs" FAIL "STEP 6 FAIL" env AXIOMS=propext bash -c "rm -rf $M/out; bash $HERE/ra_check.sh $T $M/root $M/out $M/chain.txt Mk.final"
# stage plants
cp $M/SB.tgz $M/SB.keep
case_ "plant tgz sha wrong" FAIL "tgz sha256" bash -c "rm -rf $M/root; { echo SA_T001_b0_k000 $(sha256sum < $M/SA.tgz | cut -c1-64) $M/SA.tgz; echo SB_T001_b0_k000 $(sha256sum < $M/SA.tgz | cut -c1-64) $M/SB.tgz; } > $M/l2; python3 -I $HERE/ra_stage.py $M/l2 $M/root --need $M/need.txt --toolchain \"$TC\" --engine E0"
case_ "plant unbound (no sha)" FAIL "UNBOUND" stage noshaSB
case_ "plant missing batch" FAIL "need batches not in LIST" stage dropSB
CORRUPT=1 mk_tar SB $M/SBc.tgz
case_ "plant olean differs from OLEAN.SHA256SUMS" FAIL "differ from OLEAN.SHA256SUMS" stage "" $M/SBc.tgz
mk_tar SB $M/SBx.tgz E0 "$TC" 2
case_ "plant clash (shared Tab built from other bytes)" FAIL "CLASH" stage "" $M/SBx.tgz
mk_tar SB $M/SBe.tgz E9
case_ "plant engine header" FAIL "engine line" stage "" $M/SBe.tgz
mk_tar SB $M/SBt.tgz E0 "Lean (version 4.35.0)"
case_ "plant toolchain (MANIFEST)" FAIL "toolchain" stage "" $M/SBt.tgz
GATE_TXT=none mk_tar SB $M/SBg.tgz
case_ "plant no GATE.md" FAIL "GATE.md NO_GATE" stage "" $M/SBg.tgz
GATE_TXT="VERDICT: FAIL" mk_tar SB $M/SBf.tgz
case_ "plant GATE not PASS" FAIL "GATE.md NOT_PASS" stage "" $M/SBf.tgz
DONE_EXTRA=$'e1_c0 x\n' mk_tar SB $M/SBd.tgz
case_ "plant done list names a cell with no olean" FAIL "done.tsv cells != cell oleans" stage "" $M/SBd.tgz
case_ "stage pristine again" PASS - stage
echo "pristine result:"; sed 's/^/  /' $M/pristine_result.md
[ $res = 0 ] && echo "MOCKTEST PASS" || echo "MOCKTEST FAIL"; exit $res
