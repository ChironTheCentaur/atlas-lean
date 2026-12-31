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

## 12-31 22:50Z addendum: the PC's last four big-cell batches move to the VM (PC stops after 172)
Each now heads a walker list (SHA256SUMS updated): vm-a 179, vm-b 194, vm-c 196, vm-d 395. VM total 42 batches, 1,066 cells.

| batch | name | cells | big cells (restored, not built) | restored tar(s) from |
|---|---|---|---|---|
| 179 | S2355_T011_b1_k111 | 94 | 1: e211_c0 | jaswal-sp4-data claude/project-thread-c1t2gg results/g4b-cloud-cells/<K>.tgz |
| 194 | S2355_T001_b0_k110 | 55 | 5: e209 e210 e211 e230 e231 (_c0) | same |
| 196 | S2355_T001_b0_k000 | 55 | 7: e209 e210 e211 e229 e230 e231 _c0, e231_c1 | same |
| 395 | S2275_T000_b0_k000 | 51 | 1: e77_c0 | jaswal-sp4-data-3 branch cells/20261227T233349Z (MOVED2 row: 1 part, 91,328,068 bytes, sha256 8aaa9cc32788a572ade8fa19597da85acf2d041ceaa70be044a3c4920711d2e2) |

How: rebuild_cloud.sh DEFERs a cell that has g4/bigcell/cloud-results/<K>.done whose sha is the sweep's done.tsv sha; the batch ends
PARTIAL and bigcell_close.sh RECLOSE=<n> (called by the walker) fetches the tar through gh api (hash-checked against the blob sha and
the row's sha/size), restores it, builds the piece, gates, REBUILD_CHECK, DONE. The VM bundle lacks those inputs, so unpack
g4brb_vm_bigcells.tgz (this folder and atlas-lean check_sources/; sha256 9c841d9f5ed80081740b88e2d32fdecd5d097801c4994b1a04de8040c9ec91c5,
1,929 bytes) over the mirror:   tar -xzf g4brb_vm_bigcells.tgz -C /mnt/project-files
It holds the 14 <K>.done files and a one-row cloud-results/MOVED2.tsv. All 14 .done shas equal the sweep done.tsv shas (checked 22:49Z).
Before starting, check gh reach: `gh api repos/ChironTheCentaur/jaswal-sp4-data --jq .id` (the 13 S2355 tars) and
`gh api repos/ChironTheCentaur/jaswal-sp4-data-3 --jq .id` (395). If -3 is refused, take 395 off list_d (it goes back to the PC);
the batch would otherwise end PARTIAL with nothing lost. Leave SP4 unset (no mirror clone): the close then reads the pack via gh api.
Memory/time: the 14 big cells are NOT built (restore only, ~1-3 MB each except 395's 91 MB), so no extra memory beyond the other 38;
the piece builds that import them are ordinary. Each close adds ~10-20 min (fetch, restore, piece, gate). The four together 255 cells
(241 built), ~4.6 Lean cpu-h, ~35 min at 450 cells/h plus the closes; placed first so they finish in the first ~1 h of the run.
