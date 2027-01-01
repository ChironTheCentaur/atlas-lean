# collect/ self-tests (2027-01-01, cloud container, no Lean built)

| check | good run | plants (each must be red) |
|---|---|---|
| check_closure_pA.py vs #1731 head 0788cac43aa7 | roots 245, closure 398, identical 398, rc 0 | vs e01ffe0a3d: differ 2, missing 231, rc 1 |
| census_pA.py | 30 tables, 1575 cells, PASS rc 0 | 3 dropped: OPEN rc 3; unknown id: FAIL rc 1 |
| verify_pA.py (mock tree, chmod a-w) | VERIFY_PA PASS rc 0 | cell source edited: FAIL cell-src; olean removed: FAIL cell-olean; generated file edited: FAIL generated; done line dropped: FAIL census; tree table edited: FAIL table |
| collect_pA.sh (mock ship from the real 30 tables) | rows 30/30, other generated 28/28, plant d red, COLLECT_PA PASS rc 0 | shipped ACut edited: a FAIL + GEN DIFFERS, COLLECT_PA FAIL |

Mock inputs: the real tables from prep_poleA.sh at 8256dad6f4; done lists = all table ids; CutTab a stand-in
(wire_cut reads only the cell tables). gen_acut / gen_certAFinal / gen_glue_counts outputs have not been compiled:
the first compile is final_pB.sh step 3 on the VM.
| merge_tgz.py (mock tgz, local `cat {}`) | MERGE_OK objects 2 members 3, prefix applied, rc 0 | wrong sha: rc 2; same path different bytes: rc 3; missing object: rc 1, no MERGE_OK |
| final_pB.sh per-cell source check (mock) | miss 0 once every done id has its tgz | one tgz absent: miss 1 |
| gen_cert2624Final.py --stubs (fit test, fit2624/) | 13 stubs with each field's statement cut from Pair2624Explicit.lean (blob fc696a5187f0 = #1731's) + stub certAF : CertAF; Cert2624Final built rc 0 with --no-pin (18,491 jobs) | pin on: guard_msgs error with sorryAx, rc 1; r2 given r3's theorem: Type mismatch, rc 1; NAMES without r1..r13: assert |
| final_pB.sh done lists when a cell has .done and .fail | a.done+a.fail, b.fail -> list "a" | - |
