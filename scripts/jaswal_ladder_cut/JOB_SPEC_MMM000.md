# PC job: type-000 three-sweep (mmm) cut cells of N22/N23 (2026-12-26)

Every type-000 three-sweep cell tried in a 15 GB cloud container has been killed for memory in one module
(13.1-13.4 GB peak; F21_7's single one squeezed through at 12.9 GB). All other three-sweep cells of these files are
built in the cloud or owned by a cloud thread. These need one stream with >= 20 GB free.

| NAME:TYPE | mmm cells | cloud evidence |
|---|---|---|
| F22_4:000 | 6 | T000_mmm_j012_c0: _P13 rc=1, peak 13,400 MB (cspgu2, 12-26 04:2xZ); rest not tried |
| F23_3:000 | 6 | T000_mmm_j012_c0: _Qhelev killed, peak 13,094 MB (21-6 thread); rest not tried |
| F23_4:000 | 1 | T000_mmm_j012_c0: _Qhelev killed, peak 13.3 GB (21-6 thread) |
| F22_5:000 | 1 | not yet tried (cspgu2 tries it last; it is dropped from this job if it builds) |

Counts are from the `cmmm_*` cell lines of Cut/<NAME>/C000.lean, as mmmonly.sh parses them (14 in total).
Possible later additions, owned elsewhere now: F22_3:000 (4, thread "Finish Helmholtz log stability") and
F21_6:000 (6, assembly thread; T000_mmm_j012_c0 failed at 13.4 GB). Live list: BB7-T2c/cut-cells/PC_MMM_000_PENDING.txt.

## Setup (once)
* atlas-lean `claude/project-thread-cspgu2` at this commit or later; elan; `lake exe cache get`; cc.
  The N22/N23 Cut data modules are committed, so no prep_cut.sh is needed.
* `lake build MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cells.FExDecEq`, and the four chart
  modules `...Ladder.Cut.<NAME>.C000` (the dump imports them).
* Env: `LCUT_ROOT=<persistent local dir>`; save each finished cell with `LCUT_GITSAVE=<jaswal-sp4-data checkout on the
  PC's own branch>` (pushes .done + tgz before writing .done) or `LCUT_SAVE=<durable dir>` (per-type tar).
  mmmonly.sh sets LCUT_WEXTRA=12, LCUT_PBUDGET=24000000, LCUT_CHUNK=60 unless already set. Keep LCUT_WEXTRA=12: the
  cloud cells were built with it.

## Run (one stream, nothing else beside it)
`bash scripts/jaswal_ladder_cut/mmmonly.sh F23_4:000 F22_5:000 F22_4:000 F23_3:000`
Each cell: dump alone (~1 min), then cell_driver --only. Cloud three-sweep cells took 4-50 min; the killed ones had
run 17-50 min before the kill. Restart = rerun the same command (done cells are skipped, dumps reused).
A line `<cid> FAIL` or `CELLRC ... rc!=0` means that cell failed: rerun it alone before reporting.

## Hand-back
Per cell: `<cid>.done` + `<cid>.tgz` (or the per-type tar), pushed to jaswal-sp4-data on the PC's own branch. Tell
the thread "Prove Jaswal ladder cut-file charts" the branch and commit; it appends the cut-cells/<NAME>_000.donelist
lines that the rebuild threads read.
