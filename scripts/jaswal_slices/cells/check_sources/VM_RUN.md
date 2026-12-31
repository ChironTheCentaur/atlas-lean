# Degree-16 rebuild: hand-over of the cloud boxes' tails to the spot VM (2026-12-31 20:20Z, kit owner thread Du24rJ)

Sky 20:19Z: "Stop all building and computation threads after their current part. Shift it all to my pc or spot".
Base spec (setup, gate, pilot, shipping): ../VM_REBUILD_SPEC.md (sha256 in g4/ at the time of writing). This file changes only what is listed here.

## Who builds what (disjoint; no batch is on two lists)
- Boxes FINISH their current batch, then stop (STOP.<owner>): A 212, B 074, C 314 (+308 if C has already claimed it, see below), D 307.
- VM: 38 batches, 811 cells (11 with cells, 27 zero-cell batches that build only table+piece, ~1 min each). Lists list_a..list_d.txt here,
  sha256 in SHA256SUMS. None has a big cell.
- PC: 395 (S2275_T000_b0_k000, 51 cells, 1 big cell e77_c0 that bigcell_close RECLOSE restores from jaswal-sp4-data-3), list_pc.txt.
  The VM bundle has no big-cell tars, so 395 cannot go to the VM.
- Already the PC's: its own 67 + 194, 196 (Finish thread's lane).
- If box C reports 308 already started, drop 308 from list_c.txt before walker c starts (C finishes it).

| walker | batches | cells | cpu-h (68.3 cpu-s/cell, mean of 115 rebuild batches, 8,661 cells) |
|---|---|---|---|
| vm-a | 7 | 189 | 3.6 |
| vm-b | 9 | 213 | 4.0 |
| vm-c | 10 | 201 | 3.8 |
| vm-d | 12 | 208 | 3.9 |
| total | 38 | 811 | 15.4 Lean cpu-hours |

Wall: ~2 h of builds at the spec's ~450 cells/h (20 builds under MEMBUDGET=200000), + ~1-1.5 h setup + ~20 min pilot. ~3.5-4 h VM time.
Peak memory: 5-13 GB per cell build, ~14 GB for tier-3/split cells (tier 3 builds alone); the shared gate keeps the VM total under 200 GB.

## Kit: bb3ece77574, not fb097d2961a
Main's full check needs the generated sources (rule 12-31 19:47Z). bb3ece77574 ships every .lean named in SOURCES.sha256 inside the olean tar
and checks them with sha256sum -c after unpacking. On the VM mirror set line 3 of DEG16_PLAN.md to it:
  P=/mnt/project-files/board-1215-sidework/BB7-T2f/g4/DEG16_PLAN.md; sed "3s/fb097d2961a/bb3ece77574/" $P > $P.new && mv $P.new $P
and check out bb3ece77574. Plant before the real lists (adds to the spec's pilot + done.tsv plant):
- Pilot 222 must end DONE, and its tar must hold the .lean files of SOURCES.sha256 (tar tzf | grep -c '\.lean$' = wc -l SOURCES.sha256).
- Source plants (both must fail): (1) a line appended to one cell .lean right after SOURCES.sha256 is written; (2) one cell .lean deleted, its .olean kept. Expect for each
  "olean tar failed", exit 8, nothing in OLEANS_DIR. If this plant is not run, say so; the kit owner then cannot set KIT_COMMIT.
  Scripted: `bash scripts/jaswal_slices/cells/check_sources/run_plants.sh /tmp/plants1` at the kit checkout (needs lean on PATH; prints the
  run_piece3.sh sha it checked; exit 0 only if clean PASS and both plants red). In git: atlas-lean claude/project-thread-c1t2gg,
  scripts/jaswal_slices/cells/check_sources/ (this file, the lists + SHA256SUMS, run_plants.sh, regen.sh).

## Restart-proof
Same as the spec: CKPT_EVERY=1200 (20 min loss per batch in progress on preemption), rerun the same launch lines; DONE batches are skipped,
the walker resumes its own claim, ckpt restores built cells. Ship each DONE batch as soon as it is DONE (one commit per batch to a private
-N repo, read back by sha256), so a lost VM loses no finished batch. Rows to vm-MOVED.tsv (MOVED.tsv's 7 columns); the kit owner merges.
Nothing on the VM is deleted before its push reads back.

## 12-31 23:00Z addendum: the PC's four big-cell batches (179 194 196 395) as a fifth list, no gh needed
The 38 on list_a..list_d are unchanged (sha256 equal to the c7af55bf1d4 lists). The four go on list_e.txt (order 395 196 194 179, so the VM and the PC, which starts 179 ~00:05Z, work from opposite ends; sha256 in SHA256SUMS), run by a fifth walker vm-e
(own RUNS root g4b_rebuild_vme, owner vm-e, same shared memory gate) at any time, alongside or after the 38: claims are per root and
the lists are disjoint, so it cannot stop or touch the other walkers.

| batch | name | cells | big cells (restored from a tar, not built) |
|---|---|---|---|
| 179 | S2355_T011_b1_k111 | 94 | 1: e211_c0 |
| 194 | S2355_T001_b0_k110 | 55 | 5: e209 e210 e211 e230 e231 (_c0) |
| 196 | S2355_T001_b0_k000 | 55 | 7: e209 e210 e211 e229 e230 e231 _c0, e231_c1 |
| 395 | S2275_T000_b0_k000 | 51 | 1: e77_c0 (tar sha256 8aaa9cc32788a572ade8fa19597da85acf2d041ceaa70be044a3c4920711d2e2, 91,328,068 bytes) |

No kit change and no GitHub access: bigcell_close.sh uses a tar found at g4/bigcell/cloud-results/<K>.tgz before any gh lookup
(has_tgz/get_tgz, lines 58-60). g4brb_vm_bigcells_full.tgz (sha256 c28c38729c0229b5b66832f26aede0b1681218dff2cd838fd3e3156e3c863c55,
122,215,332 bytes; also as 3 parts .p00-.p02, sums in SHA256SUMS) holds, at their mirror paths, the 14 tars, their 14 .done records
and one MOVED2 row. Every tar was fetched 22:52Z by blob sha (git hash-object), 395's also by its MOVED2 sha256 and size, and each
tar's top-module .lean hashes to the sha in its .done, which equals the sweep's done.tsv sha. Unpack over the mirror:
  cat g4brb_vm_bigcells_full.tgz.p0? | sha256sum   # must be c28c3872...
  tar -xzf g4brb_vm_bigcells_full.tgz -C /mnt/project-files
Check before launching vm-e: ls /mnt/project-files/board-1215-sidework/BB7-T2f/g4/bigcell/cloud-results/*.tgz | wc -l  = 14.
If a tar is missing anyway, the close cannot end DONE and walker vm-e (only) exits 8; its built cells stay in its ckpt and the batch
stays PARTIAL (nothing lost); the four walkers on the 38 are separate processes and go on.
Memory/time: the 14 big cells are not built, so nothing beyond the other 38; 241 ordinary cells (~4.6 Lean cpu-h, ~35 min of builds)
plus ~10-20 min per close.

GitHub copy of the parts (for a VM that cannot read the project folder): jaswal-sp4-data-3 branch vm-g4brb-bigcells @ 9a93f9c62cc7edf27f5eb85c6a0d5dcae1654d1c,
g4brb-vm/g4brb_vm_bigcells_full.tgz.p00-p02 + SHA256SUMS (blob shas read back 22:58Z). The PC fetches them and copies them to the VM.

## 12-31 23:25Z: bundle input that was missing
The bundle (vm-g4brb-inputs @ cdba987725b1) lacks g4/g4b_runs/slice_primes.json (the encoding primes per slice), sha256
d6aaa63313c42203b96ddcf0a1733682abed401ea788edd83d52dc90d4a8f55a. Any later bundle MUST include it. From kit 1 commit after d08b7bd18f9,
prep_slice.sh refuses a slice with no entry ("NOT PREPARED: no encoding primes"), and rebuild_cloud.sh stops when the stored-cell list
is absent, instead of reading both as empty. Every other input the walker reads is in the bundle, the deposit or this folder:
SWEEP_QUEUE.tsv + done.tsv (g4b_runsB), REBUILD_STORED/TIER2 lists, oleans/MOVED.tsv, gen_tab_fex.py, check_engine.py, and for vm-e
the big-cell tars + .done.
