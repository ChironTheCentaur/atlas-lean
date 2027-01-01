#!/bin/bash
# lake_missing_outputs_test.sh : which build outputs must exist for `lake build --no-build` to accept a module
# (route C question, 2027-01-01). Builds two tiny modules A, B (B imports A) in the current atlas-lean checkout, then
# removes one kind of A's outputs at a time, with Lake's own trace kept, and runs --no-build on A:olean, B, B:olean.
# Cleans up after itself. Expected (Lean 4.36.0): every removal of .c, .ilean, .ir/.ir.sig gives rc 3 on all three;
# removing only the .hash files gives rc 0 (Lake recomputes them).
set -u
PD=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs; P=$(echo $PD | tr / .)
L=.lake/build/lib/lean/$PD; I=.lake/build/ir/$PD; B=$(mktemp -d)
cleanup() { rm -f $PD/AdoptProbeA.lean $PD/AdoptProbeB.lean; find .lake/build -path "*Pairs/AdoptProbe*" -delete; rm -rf $B; }; trap cleanup EXIT
printf 'module\n\npublic section\n\ndef adoptProbeA : Nat := 41\n\nexample : adoptProbeA = 41 := by decide\n' > $PD/AdoptProbeA.lean
printf 'module\n\npublic import %s.AdoptProbeA\n\npublic section\n\ndef adoptProbeB : Nat := adoptProbeA + 1\n' $P > $PD/AdoptProbeB.lean
lake build $P.AdoptProbeB > /dev/null 2>&1 || { echo "probe build failed"; exit 1; }
cp $L/AdoptProbeA.* $I/AdoptProbeA.* $B/
restore() { for f in $B/AdoptProbeA.*; do case $f in *.c|*.c.hash|*.setup.json) cp $f $I/;; *) cp $f $L/;; esac; done; }
run() { lake build --no-build $1 > $B/log 2>&1; printf ' %s rc=%s' "${1##*.}" $?; }
for miss in none c ilean ir hashes; do restore
  case $miss in c) rm $I/AdoptProbeA.c $I/AdoptProbeA.c.hash;; ilean) rm $L/AdoptProbeA.ilean $L/AdoptProbeA.ilean.hash;;
    ir) rm $L/AdoptProbeA.ir $L/AdoptProbeA.ir.hash $L/AdoptProbeA.ir.sig $L/AdoptProbeA.ir.sig.hash;; hashes) rm $L/AdoptProbeA.*.hash;; esac
  printf 'removed %-7s' $miss; run $P.AdoptProbeA:olean; run $P.AdoptProbeB; run $P.AdoptProbeB:olean; echo; done
