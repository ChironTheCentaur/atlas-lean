# Route B job spec: rebuild c2624's degree-16 cells from source on the spot VM, then Lake-build the 13 rows

Status: **written, not approved, nothing started.** It starts only if Sky says yes to route B. Prices are in
BB7-T2f/c2624rows/MISSING_ROWS.md section 6.1: about 520-800 Lean-h, about $16-40 on the 32-core VM.

This spec reuses the tested walker setup in g4/VM_REBUILD_SPEC.md, with four changes:
- the tree is 6c831b3, not fb097d2961a;
- the list is all 405 batches;
- big cells are built on the VM;
- the 13 rows and Cert2624Final are built at the end.

## Tree

Check out atlas-lean `6c831b3ccae6df4edc93eaafa90fc9bafd8bdd13`. This is the tree ROWS_FOR_FINAL.md names. It holds the 13 row modules, and S2115/S2250 are in source.

Checked with git here:
- `scripts/jaswal_slices/cells` and `k16` are byte-identical between fb097d2961a and 6c831b3 (empty `git diff`).
- From fb097 to 6c831b3, MathlibExt changes only by 2,937 added files and 3 modified ones.
- `routeA/closure_identity.py` finds the import closure of the cells' outside imports the same at fb097, 22d128, f7cdf02, d08b7bd and 6c831b3: 176 files, plus the toolchain, the manifest and the lakefile.

Setup follows VM_REBUILD_SPEC.md "Setup", with `git checkout 6c831b3ccae6` in place of fb097. `check_engine.py .` must print `ENGINE_B_OK 62beb263...`.

## Job list (restart-proof, pieces under an hour)

| # | job | unit of restart | checkpoint | est. |
|---|---|---|---|---|
| 0 | setup, as VM_REBUILD_SPEC, at 6c831b3 | whole | idempotent | 1-1.5 h wall |
| 1 | **pilot**: `routeA/pilot_B.sh ~/atlas-lean $DEP ~/pilotB`, then `--plant` into a second OUT | one cell | pilot.tsv row per cell | 10 cells, <1 h |
| 2 | walkers a-d: `rebuild_cloud.sh vm-$w 6 list_$w.txt` over `need405.txt` split in 4 disjoint lists, OLEANS_DIR empty (so no batch is skipped as shipped) | one cell (done.tsv + ckpt) | ckpt_loop.sh, CKPT_EVERY=1200, RUNS rsync'd to the bucket every 20 min | 494-640 CPU-h measured/extrapolated |
| 3 | big cells (1,428 in bigcell/BIGCELL.tsv, 124 batches) | one cell | bigcell `.done` per cell | inside the 20% margin |
| 4 | `lake build` S2115.Closed, S2250.Closed | one module | Lake's own trace | 10-35 Lean-h (a guess) |
| 5 | `lake build` of the 11 Joins (their pieces are now Lake-built from source) | one module | Lake | minutes |
| 6 | after pA (the pB run): Cert2624Final from `routeA/Cert2624Final.lean.txt`, then `lake build`, its #guard_msgs pin, and `ra_check.sh`-style axiom print + leanchecker | one module | Lake | minutes |
| 7 | ship: per batch, sources + oleans + records to a private repo (VM_REBUILD_SPEC "Where results go"), plus vm-MOVED rows | one batch | read back sha256 | |

Job 2 spills no more than about an hour per batch in flight on preemption. In the walker:
- done.tsv is appended per passing cell;
- ckpt_cells.sh restores the built cells;
- a DONE batch is skipped.

Each walker runs at most one batch at a time, and no single cell has taken 1 h in the records (max 465 s). So every piece is under an hour. The exception is a big cell, which the pilot measures.

## Memory classes (from the records)

| class | cells | peak per cell | how it runs |
|---|---|---|---|
| ordinary | 23,765 (25,193 − 1,428) | 5-12.7 GB (DEG16_PLAN), median builds ~5-8 GB | build_cells.sh memory gate, MEMBUDGET=200000 MB: about 20 at once |
| big, est 15-20 GB | 610 | BIGCELL est | same gate (it reserves the estimate) |
| big, est 20-30 GB | 625 | BIGCELL est | same gate: fewer at once |
| big, est 30-46 GB | 193 | up to 45,664 MB est | same gate; 4 at once fill 180 GB |

Source: g4/bigcell/BIGCELL.tsv. The classes come from its `est=` field, computed by awk, and give 1,428 rows in 124 batches. On the 256 GB VM, all classes fit under the one gate. The earlier "OOM in 15 GB" verdict was about the 15 GB cloud containers.

## The pilot (job 1), exactly

Cells picked by machine:
- **No ordinary t000 batch exists.** Every non-empty t000 batch in need405 has a big cell (join with BIGCELL.tsv). So the smallest non-empty t000 batch, S2430_T000_b0_k000 (29 cells, 13 big), gives:
  - 6 ordinary cells: e0_c0 e134_c0 e135_c0 e14_c0 e17_c0 e18_c0 (the first 6 non-big ids of its done list);
  - 1 big cell: e103_c0 (the lowest est in the batch, 22,082 MB).
- 3 cells of S2385_T001_b0_k110 (55 cells, no big cell): e50_c0 e51_c0 e55_c0. No t001 rate of S2385-S2440 was ever measured.

What it reports, in pilot.tsv, for each cell:
- CPU s, wall, and peak RSS, from /usr/bin/time -v, each cell alone;
- whether the regenerated cell module's sha256 equals the original build's done.tsv line (SAME).

It passes only if all 10 cells are PASS and SAME. The `--plant` run compares one cell against another cell's sha and must FAIL.

The pilot settles the price: it replaces the 1-2x guess for t000 with a measured rate, and measures a big cell's real peak.

## What route B gives that A does not

- Every cell is elaborated and kernel-checked again from its source. A takes the builders' kernel runs on trust, bound only by sha256. The route A mock shows the gap: a declaration added with the kernel check skipped passes `#print axioms` but fails `leanchecker`.
- The sources, regenerated at 6c831b3 and compared with the original build's shas, land with the outputs. So `lake build` of the 13 rows works with a full Lake trace.

## Who runs it

The VM thread (RC), started by the coordinator after Sky's yes. This thread collects the results: it checks the vm-MOVED rows against need405.txt (as a set) and runs ra_stage.py over the shipped tars, which carry their sources this time.
