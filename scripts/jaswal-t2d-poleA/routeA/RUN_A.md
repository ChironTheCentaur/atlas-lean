# Route A: check c2624's 13 rows over the built degree-16 oleans, with no rebuild

Scripts are in `scripts/jaswal-t2d-poleA/routeA/` on atlas-lean #1738. They were plant-tested in the cloud on a core-Lean mock (`ra_mocktest.sh`, TESTS_A.md). They run where the tars are (the PC), in the c2624pc tree at 6c831b3, Lake-built.

## What is already known here (git and Python only)

- **The import bytes are the same.** The staged oleans import 7 modules from outside the staged set:
  - T2a.EvalNat, T2a.FExBridge, T2a.FastNet;
  - T2f.CellCharts, T2f.CellPiece;
  - Slices.<S>.Data.

  This was read from two real tars with ImportsOf.lean. `closure_identity.py` checks their whole atlas import closure, 176 files, against every kit tree. The closure, lean-toolchain, lake-manifest.json and lakefile are byte-identical at 6c831b3, 22d128708d, f7cdf02ef1, d08b7bd18f and fb097d2961. Plant: adding T2f.SliceGlue as a root gives DIFF on every kit.

  Lean's output is deterministic for the same input and toolchain (ADOPT_TEST), so Lean can load these oleans together with the PC's Lake build. The byte comparison below confirms it on real cells.
- `ra_stage.py` PASSes on the two real sp4 tars (S2300_T001_b0_k010 at kit 22d128, S2275_T011_b1_k000 at kit f7cdf02). It staged 912 files, and the engine header of both is ENGINE_B 62beb263….
- **Lean finds a module under the first search-path entry that has its top-level directory.** So the staged oleans cannot be a second LEAN_PATH entry beside Lake's lib: both hold `MathlibExt/`. Tested in the mock. `ra_check.sh` therefore merges them into one root made of symlinks.
- **`#print axioms` is not a kernel check.** In the mock, a theorem `False` added with the kernel check skipped (`debug.skipKernelTC`) prints "does not depend on any axioms". Only `leanchecker` refuses it. So A's trust in the cells is the builders' kernel runs, bound by sha256.

## Commands (PC, in the c2624pc tree)

```
S=<#1738 checkout>/scripts/jaswal-t2d-poleA; A=$S/routeA; TREE=<c2624pc tree at 6c831b3>
E=$(python3 -I -c "import json;print(json.load(open('<JASWAL-FINISH>/engine/ENGINE_B.json'))['combined'])")
# 0. LIST: one line per batch `<batch> <sha256 of the whole tgz (MOVED.tsv column 7)> <local .tgz>`, parts joined with cat
#    first; the 42 VM tars and the PC walker's with their own recorded sha256. 403 of 405 exist; 162 and 172 are open.
# 1. stage (read-only on the tars; writes ROOT)
python3 -I $A/ra_stage.py LIST ROOT --need $A/need405.txt --toolchain "$(lean --version)" --engine $E
#    must end STAGE PASS. Its report lists the kits: run step 1b on them.
# 1b. import closure at every kit the stage report lists (git only)
python3 -I $A/closure_identity.py $TREE 6c831b3ccae6df4edc93eaafa90fc9bafd8bdd13 <kits...> --roots $A/ext_roots.txt
# 1c. byte comparison, one small cell per kit (pick_bytecmp.py ROOT lists them), each in a scratch worktree of 6c831b3:
python3 -I $A/pick_bytecmp.py ROOT
bash $A/bytecmp_cell.sh <worktree> <tar unpacked> <batch> <cid> <deposit>          # must print BYTECMP SAME
bash $A/bytecmp_cell.sh <worktree> <tar unpacked> <batch> <cid> <deposit> --plant  # must print BYTECMP DIFF
# 2. phase 1, now: the 11 Joins (needs S2115/S2250 not at all)
REV=6c831b3ccae6df4edc93eaafa90fc9bafd8bdd13 bash $A/ra_check.sh $TREE ROOT OUT1 $A/chain_joins.txt "$(cat $A/thm_joins.txt)"
PLANT=kernel REV=... bash $A/ra_check.sh $TREE ROOT OUT1k $A/chain_joins.txt "$(cat $A/thm_joins.txt)"  # STEP 7 FAIL
# 3. phase 2, after CertAFinal (pA, the pB run ~Jan 3) is Lake-built in TREE:
cp $A/Cert2624Final.lean.txt $TREE/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Cert2624Final.lean
REV=6c831b3ccae6df4edc93eaafa90fc9bafd8bdd13 bash $A/ra_check.sh $TREE ROOT OUT2 $A/chain_c2624.txt D4Packing.CasePairs.Cert2624Final.cert2624
PLANT=sorry  REV=... bash $A/ra_check.sh $TREE ROOT OUT2s $A/chain_c2624.txt D4Packing.CasePairs.Cert2624Final.cert2624   # STEP 6 FAIL
PLANT=kernel REV=... bash $A/ra_check.sh $TREE ROOT OUT2k $A/chain_c2624.txt D4Packing.CasePairs.Cert2624Final.cert2624   # STEP 6 PASS, STEP 7 FAIL
```

In phase 2, step 4 of ra_check.sh Lake-builds whatever the chain imports that isn't built yet, S2115.Closed and S2250.Closed included. Those two hold 2,796 modules from source (10-35 Lean-h, a guess). If the c2624pc tree hasn't built them, that build is the long part: run it first as its own restart-proof job (`lake build` resumes by trace).

Plants: the default PLANT_SED targets Cert2624Final's `r4 :=` line, so phase 1 runs only the kernel plant and phase 2 runs both. `ra_check.sh` reports every step with its own PASS/FAIL line in OUT/ROUTEA_RESULT.md, with the sha256 of ROUTEA.SHA256SUMS, of ROUTEA_STAGE.tsv and of every output olean.

## What A proves, and what it doesn't compared with B

Proves:
- The 13 rows and Cert2624Final elaborate and kernel-check (leanchecker) against exactly the staged olean bytes, which are bound by sha256 to each builder's OLEAN.SHA256SUMS and to each tar's recorded sha256.
- The statement fits Cert2624F2, which Lean checks.
- The printed axioms are the standard three.
- The import closure of the adopted bytes is source-identical to 6c831b3.

Does not prove:
- That the ~25k cells were kernel-checked. That rests on the builders' Lake runs: `#print axioms` cannot see a skipped kernel check (mock plant).
- That Lake accepts the result: there are no traces and no .ilean/.ir/.c for the cells.
- For the cloud tars, nothing shows the sources: they are regenerable, and the regeneration check passed on 2 batches (MISSING_ROWS 4C).

`LC_EXTRA=<cell modules> LC_FRESH=1` adds a kernel re-check of cells. That is the kernel half of B, in chunks, on the VM. bytecmp_cell.sh times leanchecker on one cell, to price it.
