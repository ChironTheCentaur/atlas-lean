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

## Order of steps on the PC (smoke first, as the coordinator asked: one batch, one Join, then all)

1. **One batch.** S2275_T011_b1_k000, the sp4 `g4brb-oleans-full` tar, sha a3c3b8d1…, already read here.
   - `ra_stage.py` with a one-line LIST and a one-line need file: STAGE PASS.
   - `bytecmp_cell.sh` on its cell e1_c0 (pick_bytecmp's pick for kit f7cdf02): BYTECMP SAME, and `--plant` gives DIFF.
2. **One Join: S2275, the only slice with 5 pieces.** The 5 batches are in 3 places:

   | batch | where | sha256 of the joined tgz |
   |---|---|---|
   | S2275_T001_b1_k000 | jaswal-sp4-data-15 `oleans/` | MOVED.tsv |
   | S2275_T011_b0_k000 | jaswal-sp4-data-15 `oleans/` | MOVED.tsv |
   | S2275_T011_b1_k000 | sp4 `g4brb-oleans-full` | MOVED_PC.tsv |
   | S2275_T000_b0_k000 | VM 22-deg16 ship | the VM's record |
   | S2275_T001_b0_k000 | VM 22-deg16 ship | the VM's record |

   Then `grep ^S2275 need405.txt > need_S2275.txt`. Stage, then `ra_check.sh` with a one-line chain (the S2275 Join module)
   and THM `D4Packing.CasePairs.T2f.S2275.Join.row`. Then the same with PLANT=kernel, which must give STEP 7 FAIL.
3. **All 405.** Stage everything with need405.txt. Batches 162 (S2385_T001_b0_k010) and 172 (S2385_T001_b1_k111) are PC walker outputs on E: and Drive (the PC thread, 01-01): list them with their recorded sha256 like the rest.
   Then phase 1 (11 Joins), then phase 2 after pA.

## The original kernel-run records, per batch

Route A rests on these records, and they are inside each batch tar:
- **GATE.md** (gate_piece.sh): the cells are bound to their checked bytes, the piece module builds, the piece's axioms are standard, and it ends `VERDICT: PASS`.
- **done.tsv**: line 1 is `#engine=<ENGINE_B>`. Then there is one line per cell module that built with exit 0 and no `error`: `<cid> <sha256 of its source>`.
- REBUILD_CHECK.tsv (cloud rebuilds): each cell's old and new source sha, with verdict `same`.

`ra_stage.py` now requires, for every batch:
- GATE.md saying `VERDICT: PASS`;
- done.tsv's cell set equal to the set of `Cells/<piece>_<cid>.olean` in the tar;
- the engine line.

ROUTEA_STAGE.tsv has columns gate, done_cells and cell_oleans. A batch without a PASS gate FAILs the stage unless it is named in `--no-gate-ok`, which the report lists. So **the list of batches without a record is the stage report's own output on the PC**, over all 405. From here I can read only two tars: both gates are PASS, with 51/51 and 93/93 cells. Mock plants: no GATE.md, a GATE that is not PASS, and a done list naming a cell with no olean all FAIL. The folder copies (g4b_runsB/<batch>/done.tsv, the rebuild dirs' DONE and cells.out) are second copies, and the stage doesn't need them.

## r1 and r2 (S2115, S2250 bodies)

- At #1284's head 83532d3242, the closures of S2115.Closed and S2250.Closed are byte-identical to 6c831b3: 2,012 and 1,159
  files, plus the toolchain, manifest and lakefile (closure_identity's walk, run here). So outputs of a #1284 build would load.
- The outputs of that build were container-local (HANDOFF_SLICE_CLOSE.md: "Oleans in /home/user/atlas-lean are
  container-local") and are not saved anywhere I can find.
- g4/oleans-S2250 (709 MB, in the folder) was built at b354d02b3, before engine B. At b354d, 87 files of S2250's closure
  differ (FastFEx, FExBridge, FastFExPieces among them) and 821-843 are missing. **Not loadable.**
- g4/S2115 was archived 12-27 to jaswal-archive @ cb2e035620, which this session can't read. Its README names the commit it
  was built at. Load it only if `closure_identity.py` of S2115.Closed between that commit and 6c831b3 says SAME.
- Otherwise r1 and r2 are a Lake build on the PC: 2,012 + 1,159 closures, mostly the 2,772 body modules. #1284's notes say
  at most 2 jobs on 16 GB, 1 for the largest charts, and one file was over 7.8 GB.

### The two archived r1/r2 builds (checked 23:50Z, git only)

Two archived builds exist:
- the S2115 archive, built at 1a91debd6b (#1249);
- the Drive set g4-small-builds-2026-12-25, built at 196227f3f0 (#1284).

Both are **engine C**: FExBridge blob b56a241, FastFEx 604cfba. Engine C is engine B plus the k = 16 Legendre row:
- `legData` has a `16` case;
- `FastTab.matches` and `g3ok` check `nr ≤ 17` rather than `≤ 16`;
- `ev_legListEx`, `ev_g3Ex` and `ev_g3Ex_split` take `nr ≤ 17`;
- the private `Hk_closed` proves k ≤ 16.

C was not dropped for an error. On 12-25 00:13Z the engine was frozen at B, because most of the finished work was on B (ENGINE_VERSIONS.md), and C's extra row moved to add-on modules under new names (FastFEx16, FExBridge16).

Against 6c831b3 (engine B):
- **The changed constants are definitions and theorem statements that every chart uses**, not just proofs. They keep the same names.
- **The two versions would meet in one environment.** The degree-16 cells import T2a.FExBridge, and so do the pole slices and every T2a chart (ENGINE_VERSIONS closure check).
- **The archived bodies can't be reused.** A module is reusable only if its whole import closure is unchanged, and that holds for 170-171 modules of each closure but for **0 of the 1,825 S2115 bodies and 0 of the 973 S2250 bodies**.
- **Renaming the 20 files under new module names** would mean new constant names inside the oleans, so the archived oleans would not load: it is a rebuild.
- **A statement-only file doesn't help.** Lean imports load every transitive olean into the one environment.

**Recommendation: build r1 and r2 from source at 6c831b3 with Lake on the PC.** The same small form on engine C took about 8 Lean-h (ENGINE_VERSIONS: "slices rows 1-2 (now #1284 @ 196227f3f0) about 8"). Use 1-2 jobs: one file passed 7.8 GB, and it built alone in 14.3 GB. So expect about 4-8 h wall, restart-proof by Lake's trace, with no VM.

## import all

- The staged oleans import nothing with `import all`: 0 of the 1,338 imports of the 152 oleans in the two real tars
  (ImportsOf.lean prints the flag). The generators (gen_cells, gen_cellfex, gen_piece, gen_celltab, gen_tab_fex) emit none.
- `import all` appears only inside engine modules that the PC builds itself from identical source (FastFEx16, FExBridge16,
  CellCharts16, FastFEx16Chunk, FastFExChunk, CeilChart). So their .private data is read only by other modules of the same
  PC build, which are consistent with each other.
- The staged modules see only the public .olean of those engine modules, and the PC evidence says the .olean files match.
- A .server/.private byte difference therefore can't change what the staged proofs refer to. A content difference in a
  public .olean would show as a failed compile in step 5 or a leanchecker failure in step 7.

## Commands (PC, in the c2624pc tree)

```
S=<#1738 checkout>/scripts/jaswal-t2d-poleA; A=$S/routeA; TREE=<c2624pc tree at 6c831b3>
E=$(python3 -I -c "import json;print(json.load(open('<JASWAL-FINISH>/engine/ENGINE_B.json'))['combined'])")
# 0. LIST: one line per batch `<batch> <sha256 of the whole tgz (MOVED.tsv column 7)> <local .tgz>`, parts joined with cat
#    first; the 42 VM tars and the PC walker's with their own recorded sha256. All 405 exist: 297 cloud (MOVED.tsv), 64 PC (MOVED_PC.tsv), 42 VM 22-deg16, and 162 + 172 on the PC (E:, Drive).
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
