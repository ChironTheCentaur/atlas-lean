# c2624 sign tests on the PC (Jaswal `cases.c2624`, pair (26,24))

This directory runs every Bernstein sign test of the 28 deposit files behind `Cert2624F` through the Lean
kernel. There are 13 slices and 15 poles, about 20,500 charts and 3.13M boxes. It uses the packed engine
`PackedBernstein.check` from main and the kill-test generator of PR #878 (`gen2624b.py`, B = 56, C = 48).
The same file is copied here, and `model.py` is 14× faster with byte-identical output: on one
19×19×19 chart the old and new versions wrote the same 39 modules.

**What a passed run shows, and what it does not.** Each piece module proves
`check cfg pc hx hy = true` by `decide +kernel`. That is, the engine accepts a sub-box of a chart, starting
from literals rounded from the deposit's own chart polynomial. A piece is not yet a statement about
`Cert2624F`. Two steps are still missing, and both are Lean work for a later rung:

1. The top of each chart's tree, which is about one box per node: `FastCut.check_fill` of #902 joins the
   pieces back to the root.
2. Binding the root literal to the chart polynomial built from `MarkedData` rows. The binding only has to
   show that the literal is a lower bound, as in `bindFExScaled` of #902, so these pieces stay valid
   whatever rounding the binding uses. For the slices, this needs `BentCertF`/`StepCertF` row glue that
   does not exist yet.

So a COMPLETE verdict here means every sign test of the field passes in the kernel at these settings,
with the cost measured. It does not prove the field.

## Files

| file | role |
|---|---|
| `job.py RUN FILE [BUDGET_S]` | one step on one deposit file: runs the deposit checker, rebuilds each new chart's tree, generates its pieces and checks each piece with `lake env lean -o`; stops at the first chart boundary after BUDGET_S (exit 3), exit 0 when the file is finished |
| `drive.sh RUN W NW` | worker W of NW: loops `job.py` over its share of the 28 files (heaviest first), with one `flock` per file |
| `pc_setup.sh` | idempotent WSL setup: elan, this branch, Mathlib cache, `PackedBernstein` build, venv with python-flint 0.8.0, deposit (release v1, sha256 checked) |
| `pc_drive.sh [NW]` | launches NW detached workers; does nothing if they already run; rerun after any restart |
| `pc_status.sh` | coverage table (`report.py`): charts, boxes, pieces passed/failed per file, kernel hours, peak RSS, chart sets compared with the census |
| `gen2624b.py`, `model.py`, `calib.json` | generator and engine model (PR #878 tools; `model.py` memoized) |
| `census/` | the per-chart census of 23 files (BB7-T2f, 12-18), used by `report.py` to compare chart SETS |

Records go to `RUN/res/<file>.charts.tsv` (one line per finished chart: index, boxes, depth, pieces, status,
shape, generation s, kernel s) and `RUN/res/<file>.pieces.tsv` (module, sha256, boxes, rc, wall s, peak RSS MB).
Each line is fsync'd. A piece counts only with rc 0 and no `error`, `warning` or `sorry` in its output.

## Restart-proof

- The checkpoint is one chart. A step fast-forwards the checker past every recorded chart: `test_chart` returns
  the recorded boxes and depth without recomputing them. After a restart, at most the chart in progress is
  redone, and within it, pieces whose module sha256 already passed are skipped. The longest chart measured
  is 505 s.
- A step stops at the first chart boundary after 45 min, so no process runs much over 55 min.
- `pc_drive.sh` is idempotent, so a scheduled relaunch (for example every 30 min) resumes the run.
- Results are small: under 50 MB of TSV in `RUN/res`. Copy them off the PC periodically.

## Measured in the cloud (12-23, 4 cores, 15 GB)

| what | measured |
|---|---|
| step start-up (deposit checker set-up before the first chart) | 56-70 s |
| pole file `pole_2.385-2.398`, charts 0-9 (10 charts, 6,488 boxes) | 48/48 pieces accepted |
| its chart 9, 19×19×19 with the Gram multiplier, 6,365 boxes | tree 3 min, generation 35 s (after the speed-up), 39 pieces, kernel 317 s, peak 4.2 GB |
| `slice_2.385-2.400` chart 1, 35×34×33, ~1,500-bit coefficients, 497 boxes (the largest tensor of the field) | tree + generation 132 s, 25 pieces, kernel 373 s, peak **6.0 GB** |
| planted control (`C2624_PLANT=leaf`, one leaf flipped) on pole charts 0 and 1 | both refused (`decide` proved the proposition false), recorded `FAIL1` |
| restart | second step fast-forwarded 7 recorded charts, resumed at chart 7; second worker on the same file refused by the lock |

The cost model of PR #878 predicted 228 s of kernel for chart 9, and 317 s was measured. That is 1.4×, inside
its stated 1-2.6× undercount.

## Job spec (for the PC queue)

| item | value |
|---|---|
| pieces of work | about 150-200 steps of at most ~55 min each (`job.py`), 28 files; checkpoint per chart |
| memory per worker | one Lean process at a time, peak 6.0 GB measured (`C2624_MEM_MB=5000` sets the piece size), plus Python under 1 GB, so **7 GB per worker** |
| CPU | 1 core per worker |
| total compute | ESTIMATE 70-125 kernel-hours, plus 20-25 CPU-hours of Python (chart trees about the census's test_chart time, generation, start-ups) |
| wall time | ESTIMATE 2 workers (14 GB): 2-3 days; 3 workers (21 GB): 1.5-2 days |
| disk | atlas-lean checkout with Mathlib cache ~8 GB; with `C2624_KEEP=none` (default), passed pieces are deleted (sha256 kept, regeneration is byte-identical), so under 1 GB more; `C2624_KEEP=lean` keeps the sources (~8 GB); `C2624_KEEP=all` keeps the `.olean` files (~35 GB) |
| network | setup only (GitHub clone, Mathlib cache, deposit release) |

```
bash pc_setup.sh            # once, and after a wipe (idempotent)
bash pc_drive.sh 2          # launch 2 workers; rerun after any restart
bash pc_status.sh           # progress; VERDICT COMPLETE when all 28 files finished with 0 failures
```
