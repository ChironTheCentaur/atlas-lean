# Jaswal c2720 cut cells (F27_20_le): spec for the PC queue

Owner: thread "Prove Jaswal cases c2720 and c2820". Branch `claude/project-thread-sgoqlv` of atlas-lean
(on #902's branch `antigravity/bb7-t2a-r3b`). Everything below is in `scripts/jaswal_t2a_cut/`.

## What a job is
One cut cell = one Lean proof `cell` (0 ≤ L − rowT on the cell), generated and built in 15–40 modules,
one Lean process at a time (`build_seq.sh`, which also retries once after an OOM kill, exit 137).
`cell_driver.py FILE TYPE` walks every cell of a triple type and writes, per cell, in
`$C2720_ROOT/cells-v2/<FILE>/<TYPE>/`: `<cid>.done` (JSON: build lines, wall time, peak RSS, sha256 of every
module built) plus `mods/<cid>.tgz` (the modules), or `<cid>.fail` (log). Before it, `dump_driver.sh` writes
the cells' Bernstein data in 24-cell chunks to `$C2720_ROOT/dump-v2/<FILE>/<TYPE>/cNNN.tsv.gz` (~10 s per cell).

## Restart-proof
Every checkpoint is under an hour: a dump chunk is ~4 min, a cell is 4–40 min. A chunk counts only once it is
renamed into place; a cell counts only once its `.done` exists. After any restart rerun the same command:
finished chunks and cells are skipped, and at most the cell in flight is redone.

## Split (so no cell runs twice)
- **PC**: the 33 three-sweep cells (`T<type>_mmm_*`; 000: 6, 001: 9, 011: 9, 111: 9):
  `bash run_all.sh le only 000 001 011 111`
- **Cloud** (this thread): every other cell (325), types 000, 001, 011, 111, with `--big skip`.
  If the PC has room for more, it can take all of types 011 and 111 (`bash run_all.sh le skip 011 111`,
  about 164 cells); say so first, and the cloud batch stops before those types. Rebalance only by message.

## Size (measured in a 15 GB cloud container)
- Three-sweep cell: pieces on a 28×28×28 grid at ~1360 bits. Modules peak 8–13.4 GB; the container killed the
  elevation module at 13.4 GB. Budget **≥ 20 GB free per Lean job**. About 35 min per cell with all modules
  (33 cells ≈ 20 h on one stream).
- Other cells: 4–5 min, peak up to ~12.9 GB (two-sweep), 7 GB (one-sweep).
- `lake` in one checkout runs one build at a time. For parallel streams use one checkout per stream, each with
  its own `ATLAS`, `C2720_WORK` and a disjoint list of types, all writing into the same `C2720_ROOT`.

## Setup (once per checkout)
- `git fetch origin claude/project-thread-sgoqlv && git checkout FETCH_HEAD`; Lean as pinned by `lean-toolchain`;
  `lake exe cache get`; then
  `lake build MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.CutTab
   MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Cut.L000 ...Cut.L001 ...Cut.L011 ...Cut.L111`.
- python3 (stdlib only), bash, gzip, tar.
- Env: `ATLAS=<checkout> C2720_ROOT=<persistent dir> C2720_WORK=<scratch dir>`; `elan` on PATH.

## Hand-back
The whole `$C2720_ROOT/cells-v2/le/` tree (markers + `mods/*.tgz`), as a tarball on the PC results branch or in the
project folder. The cloud thread unpacks the modules, re-checks each sha256 against its `.done`, and writes the
per-type assembly. Report counts of `.done` / `.fail` per type; send the log of any `.fail`.
