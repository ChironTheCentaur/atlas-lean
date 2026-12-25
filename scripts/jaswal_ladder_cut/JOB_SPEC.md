# Jaswal ladder cut files: spec for the PC queue (numbers measured in a 15 GB cloud container)

Owner: thread "Prove Jaswal ladder cut-file charts". Branch `claude/project-thread-cspgu2` of atlas-lean.
Everything below is in `scripts/jaswal_ladder_cut/` (README.md there says what a cell proves).

## What a job is

One cut cell = one Lean theorem `cell` (the per-cell hypothesis of `TripleCut.tripleBound_rowT_cut`, or of
`FExRootB.tripleBound_rowTB_cut` for N22 m5), generated and built as 40-60 modules, one Lean process at a time
(`build_seq.sh`, one retry after an OOM kill, exit 137). `run_all.sh BIG NAME...` walks, for each file NAME and
triple type, first the dump (`dump_driver.sh`: Lean prints each cell's Bernstein data, 24-cell chunks), then the
cells (`cell_driver.py`), writing per cell `$LCUT_ROOT/cells/<NAME>/<TYPE>/<cid>.done` (JSON: build lines, wall time,
peak RSS, sha256 of every module) plus `mods/<cid>.tgz`, or `<cid>.fail` (log).

## Restart-proof

Every checkpoint is under an hour: a dump chunk ~5-10 min, one Lean module of a cell 1-15 min. A dump chunk counts
only once renamed into place; a cell only once its `.done` exists. The cell's modules are written into the checkout
and built one at a time, so their `.olean`s in `.lake` persist: after a restart, rerun the same command; finished
chunks and cells are skipped, and the cell in flight resumes at the module that was building (lake rebuilds only
what is missing). Keep a WSL keepalive running.

## Files and cells

| NAME | file | cells (000/001/011/111) | three-sweep (mmm) |
|---|---|---|---|
| F22_4 | ladders/N22/m4.json | 88/88/91/91 = 358 | 33 |
| F23_3 | ladders/N23/m3.json | 88/88/91/91 = 358 | 33 |
| F23_4 | ladders/N23/m4.json | 63/63/88/88 = 302 | 14 |
| F22_3 | ladders/N22/m3.json | 80/80/80/80 = 320 | 16 |
| F22_5 | ladders/N22/m5.json (root(b), 96/64-bit boxes) | 63/88/88/88 = 327 | (counting) |

## Size (measured, 15 GB cloud container, 4 cores)

- One-sweep cell (N22 m4 `T000_00m_j0_c0`, 37 pieces): 40 modules, 15.4 min, peak 8.0 GB; modules tgz 0.7 MB.
  About 11 of the 15 min is Lean start-up per module (`LCUT_QGROUP=1 LCUT_PBUDGET=24000000` cut the module count).
- Grouped (`LCUT_QGROUP=1 LCUT_PBUDGET=24000000`): same cell in 13 modules, 12.5 min, peak 8.4 GB (Lean start-up
  is ~30 s and ~4-5 GB per module, so grouping saves only ~20%).
- Two-sweep cell (N22 m4 `T000_0mm_j12_c0`): 60 modules, 30 min, peak 8.5 GB.
- N22 m5 one-sweep cell (root(b)): 31 min, standard axioms; its field plant fails at the P16 module as it should.
- Three-sweep cells: not run in the cloud (c2720's needed 13.4 GB; budget >= 20 GB free per stream).
- Dump: ~330 MB gzip per 24 cells (~5 GB per file); keep `LCUT_ROOT` on a local disk, not the project folder.

## The ask

**PC job: the three-sweep (`mmm`) cells, 96 in all**, which do not fit a 15 GB container:

```
bash scripts/jaswal_ladder_cut/run_all.sh only F22_4 F23_3 F23_4 F22_3
```

Order is by readiness (F22_4 first). The cloud thread runs the other cells (`run_all.sh skip ...`), so the two never
build the same cell (`--big only` builds only `mmm` cells; `--big skip` writes a `.big` marker for them instead).
If the PC has spare streams beyond that, say so and the thread will hand over whole types (one `NAME TYPE` pair per
stream, `cell_driver.py NAME TYPE --big skip`), marked in the cloud with `STATE/PC_OWNS`.

## Setup (once per checkout)

- `git fetch origin claude/project-thread-cspgu2 && git checkout FETCH_HEAD` (needs >= 2e1321a5c, the k = 15 engine);
  elan; `lake exe cache get`.
- Deposit unzipped at `$DEP` (`DEP=.../sphere-packing-dimension-4-data`); `pip install python-flint` (only for prep).
- Data, Tabs, CutTabs and cell tables are committed; build them once:
  `lake build MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Cut.<NAME>.CutTab` and `.C000 .C001
  .C011 .C111` for each NAME.
- Env: `ATLAS=<checkout> LCUT_ROOT=<persistent local dir> LCUT_WORK=<scratch dir>`; `elan` on PATH. On a machine
  whose local disk may vanish (cloud), also `LCUT_SAVE=<durable dir>`: each finished cell is appended to
  `<dir>/<NAME>_<TYPE>.tar` and restored from it at start-up.

## Hand-back

`$LCUT_ROOT/cells/` (markers + `mods/*.tgz`, not the dumps) as a tarball in the project folder. The thread unpacks
the modules, re-checks each sha256 against its `.done`, and writes the per-type assembly.

## Cosine ceilings (F23_3, F23_4)

`cell_driver.py` uses the ceilings of `Cut/F23_m/CeilTab.lean` by itself (README, "Cosine ceilings"). Needs `cc`. Build
`…Ladder.Cut.F23_3.CeilTab` / `…F23_4.CeilTab` with the CutTabs. Keep all finished cells; rerun only the heavy lists.
