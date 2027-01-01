# Route A plant tests (cloud container, core Lean 4.36.0; 2027-01-01T23:32:43Z)

## ra_mocktest.sh (toy world: 2 batch tars, 2 Joins, Final)
```
ok   stage pristine: PASS 
ok   check pristine: PASS 
ok   check several theorems: PASS (axioms of 3 theorems)
ok   plant sorry, several theorems: FAIL (STEP 6 FAIL)
ok   plant sorry (row SB := sorry): FAIL (STEP 6 FAIL)
ok   plant kernel (False, kernel check skipped): step 6 still PASS: FAIL (STEP 6 PASS)
ok   plant kernel: step 7 FAIL: FAIL (STEP 7 FAIL)
ok   plant engine mismatch (tree): FAIL (STEP 1 FAIL)
ok   plant toolchain (check): FAIL (STEP 2 FAIL)
ok   plant staged byte changed after staging: FAIL (STEP 3 FAIL)
ok   plant overlap (staged module also in Lake lib): FAIL (STEP 3 FAIL)
ok   plant missing import, no build: FAIL (STEP 4 FAIL)
ok   missing import, built by BUILD: PASS (STEP 4 PASS)
ok   plant axioms set differs: FAIL (STEP 6 FAIL)
ok   plant tgz sha wrong: FAIL (tgz sha256)
ok   plant unbound (no sha): FAIL (UNBOUND)
ok   plant missing batch: FAIL (need batches not in LIST)
ok   plant olean differs from OLEAN.SHA256SUMS: FAIL (differ from OLEAN.SHA256SUMS)
ok   plant clash (shared Tab built from other bytes): FAIL (CLASH)
ok   plant engine header: FAIL (engine line)
ok   plant toolchain (MANIFEST): FAIL (toolchain)
ok   plant no GATE.md: FAIL (GATE.md NO_GATE)
ok   plant GATE not PASS: FAIL (GATE.md NOT_PASS)
ok   plant done list names a cell with no olean: FAIL (done.tsv cells != cell oleans)
ok   stage pristine again: PASS 
MOCKTEST PASS
```
## ra_stage.py on two real sp4 tars (S2300_T001_b0_k010 kit 22d128, S2275_T011_b1_k000 kit f7cdf02)
```
batches read 2, files staged 912, kits 22d128708d,f7cdf02ef1, unbound 0
STAGE PASS
22d128708d26832bda0b14cb16aea572a07ae991 S2300_T001_b0_k010 e4_c0 93 23120
f7cdf02ef14368f2743045e18599e8e3726eb75f S2275_T011_b1_k000 e1_c0 51 37888
```

## closure_identity.py (git only)
```
REF 6c831b3ccae6: 176 atlas files in the closure of 16 roots
KIT 22d128708d26 SAME 176 files (+ toolchain, manifest, lakefile)
KIT f7cdf02ef143 SAME 176 files (+ toolchain, manifest, lakefile)
KIT d08b7bd18f9a SAME 176 files (+ toolchain, manifest, lakefile)
KIT fb097d2961a2 SAME 176 files (+ toolchain, manifest, lakefile)
CLOSURE_IDENTICAL
plant (+T2f.SliceGlue as a root):
REF 6c831b3ccae6: 177 atlas files in the closure of 17 roots
KIT 22d128708d26 DIFF 1: MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/SliceGlue.lean
KIT f7cdf02ef143 DIFF 1: MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/SliceGlue.lean
CLOSURE_DIFFERS
```

NOT run here: bytecmp_cell.sh and pilot_B.sh (need a Lake-built 6c831b3 tree); ra_check.sh on the real chain.
