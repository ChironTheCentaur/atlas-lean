#!/usr/bin/env bash
# join_slice.sh SLICE SRC_DIR... : build and check the join of one c2624 slice (rows r3-r13 of Cert2624F2).
# Run from the atlas-lean root, after the closure of Slices/<SLICE>/Assembly is built (lake build, one heavy module at a
# time). Steps, each must pass, the report goes to .lake/build/c2624-joins/<SLICE>/REPORT.tsv:
#  1 install_batches.py: every batch's .olean/.private/.server checked against its OLEAN.SHA256SUMS, into the lake lib
#  2 lake build of the slice's Assembly and the T2a modules the pieces import (no-op when built)
#  3 Join.lean = check_dep.py --join output (the committed file must be what the generator writes)
#  4 lake env lean -o Join.olean, timed (wall, peak RSS of the largest child process)
#  5 #print axioms row = [propext, Classical.choice, Quot.sound]
#  6 pin_row.py: row has the type of its Cert2624F2 field
#  7 plants, each must FAIL: dropped piece, wrong branch (check_dep), wrong row (pin_row), sorry (axiom grep),
#    corrupted olean byte (install_batches)
# Exit 0 only if all pass. The report binds the result to sha256 of Join.lean, Join.olean and the input list.
set -u
S=$1; shift
cd "$(dirname "$0")/../../.." || exit 2
export PATH=$HOME/.elan/bin:$PATH
A=scripts/jaswal_slices/assembly; MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs
SD=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$S; LIB=.lake/build/lib/lean
O=.lake/build/c2624-joins/$S; mkdir -p "$O"; R=$O/REPORT.tsv; : > "$R"; fail=0
rep() { printf '%s\t%s\t%s\n' "$1" "$2" "$3" | tee -a "$R"; [ "$2" = PASS ] || fail=1; }
STD='[propext, Classical.choice, Quot.sound]'
python3 -I $A/install_batches.py "$S" "$@" > "$O/install.log" 2>&1; rc=$?
rep install $([ $rc = 0 ] && echo PASS || echo FAIL) "$(grep -c '^OK' "$O/install.log") batches OK, $(grep -vc '^OK' "$O/install.log") not"
[ $rc = 0 ] || { cat "$O/install.log"; exit 1; }
lake build $MP.T2f.Slices.$S.Assembly $MP.T2a.EvalNat $MP.T2a.FastNet $MP.T2a.FastFEx16Chunk $MP.T2a.FastFExChunk $MP.T2a.HexInt > "$O/build.log" 2>&1; rc=$?
rep assembly-closure $([ $rc = 0 ] && echo PASS || echo FAIL) "lake build rc=$rc"
python3 -I $A/check_dep.py "$S" scripts/jaswal_slices/cells/gen_piece.py - "$O/Join.gen.lean" --join > /dev/null
cmp -s "$O/Join.gen.lean" "$SD/Join.lean"; rc=$?
rep join-is-generated $([ $rc = 0 ] && echo PASS || echo FAIL) "sha256 $(sha256sum < "$SD/Join.lean" | cut -c1-16)"
python3 -I -c 'import resource,subprocess,sys,time
t=time.time(); rc=subprocess.run(sys.argv[2:],stdout=open(sys.argv[1],"w"),stderr=subprocess.STDOUT).returncode
print("%d %.0f s %.2f GB" % (rc, time.time()-t, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1048576)); sys.exit(rc)' \
  "$O/join.log" lake env lean -o "$LIB/${SD}/Join.olean" "$SD/Join.lean" > "$O/join.time"; rc=$?
W=$(awk '{print $2, $3}' "$O/join.time"); M=$(awk '{print $4, $5}' "$O/join.time")
grep -q 'error' "$O/join.log" && rc=1
rep join-build $([ $rc = 0 ] && echo PASS || echo FAIL) "rc=$rc wall $W peak $M olean sha256 $(sha256sum < "$LIB/$SD/Join.olean" 2>/dev/null | cut -c1-16)"
printf 'import %s.T2f.Slices.%s.Join\n#print axioms D4Packing.CasePairs.T2f.%s.Join.row\n' $MP $S $S > "$O/Ax.lean"
lake env lean "$O/Ax.lean" > "$O/ax.log" 2>&1
grep -qF "depends on axioms: $STD" "$O/ax.log" && ! grep -q error "$O/ax.log"; rc=$?
rep axioms $([ $rc = 0 ] && echo PASS || echo FAIL) "$(grep -o 'axioms: .*' "$O/ax.log" | head -1)"
python3 -I $A/pin_row.py "$S" "$O/Pin.lean" > "$O/pin.log"; lake env lean "$O/Pin.lean" >> "$O/pin.log" 2>&1
! grep -q error "$O/pin.log"; rc=$?
rep pin-row $([ $rc = 0 ] && echo PASS || echo FAIL) "$(head -1 "$O/pin.log")"
# plants: each must be red
plant() { # name file-to-compile
  lake env lean "$2" > "$O/plant-$1.log" 2>&1
  if grep -q error "$O/plant-$1.log"; then rep plant-$1 PASS "red: $(grep -m1 -o 'error: .\{0,80\}' "$O/plant-$1.log")"; else rep plant-$1 FAIL "compiled clean"; fi; }
for p in drop-piece wrong-branch; do
  python3 -I $A/check_dep.py "$S" scripts/jaswal_slices/cells/gen_piece.py - "$O/Plant_$p.lean" --join --plant $p > /dev/null; plant $p "$O/Plant_$p.lean"; done
python3 -I $A/pin_row.py "$S" "$O/PlantPin.lean" --plant > /dev/null; plant wrong-row "$O/PlantPin.lean"
printf 'import %s.T2f.Slices.%s.Join\nopen D4Packing.CasePairs.T2f.%s.Join in\ntheorem planted : type_of%% row := sorry\n#print axioms planted\n' $MP $S $S > "$O/PlantSorry.lean"
lake env lean "$O/PlantSorry.lean" > "$O/plant-sorry.log" 2>&1
grep -qF "depends on axioms: $STD" "$O/plant-sorry.log" && rep plant-sorry FAIL "axiom check passed a sorry" || rep plant-sorry PASS "red: $(grep -o 'axioms: .*' "$O/plant-sorry.log" | head -1)"
python3 -I $A/install_batches.py "$S" "$@" --plant-corrupt > "$O/plant-corrupt.log" 2>&1 && rep plant-corrupt FAIL "corrupt byte accepted" || rep plant-corrupt PASS "red: $(grep -m1 FAIL "$O/plant-corrupt.log" | cut -c1-80)"
rep binding PASS "Join.lean $(sha256sum < "$SD/Join.lean" | cut -c1-64) Join.olean $(sha256sum < "$LIB/$SD/Join.olean" 2>/dev/null | cut -c1-64) inputs $(sha256sum < .lake/build/c2624-inputs/$S.tsv | cut -c1-64)"
[ $fail = 0 ] && echo "JOIN $S PASS" || echo "JOIN $S FAIL"
exit $fail
