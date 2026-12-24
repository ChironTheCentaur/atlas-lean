# Jaswal 28-20 root(b) cut cells: spec for the PC queue

Owner: thread "Build Jaswal 28-20 chart cells". Branch `claude/project-thread-837y4h` of atlas-lean (draft PR #1138,
on #1097). Everything below is in `scripts/jaswal_rootb_cut/`.

## What a job is
One cut cell = one Lean theorem `cell` (`rowTB S … ≤ L` on the cell, for every System with S.h = ū), generated and
built in about 40 modules, one Lean process at a time (`build_seq.sh`, one retry after an OOM kill).
`work.py` walks units, dumps each unit's Bernstein data (Lean), runs `cell_driver.py` on it and writes, per cell, in
`$R2820_ROOT/cells/<FILE>/<TYPE>/`: `<cid>.done` (JSON: build lines, wall, peak RSS, sha256 of every module) plus
`mods/<cid>.tgz`, or `<cid>.fail` (log).

## The PC's share: the 65 three-free-mark cells (`T<ttt>_mmm_*`)
    python3 -I scripts/jaswal_rootb_cut/work.py 0 1 only F28_20_m8:000,001,011,111 F28_20_m7:000,001,011,111 F28_20_m6:000,001,011,111
In `only` mode a unit is one cell, dumped alone (`DUMP_ONLY`). For two streams use two checkouts and
`work.py 0 2 only …` / `work.py 1 2 only …` with the same file list (disjoint by construction).
Cloud workers run `work.py K 12 skip <same list>` and never build an mmm cell (they mark it `.big`).

## Restart-proof
A dump is under 1 min per cell, a light cell about 40 min, an mmm cell est. 1-2 h (one module at a time, each well
under an hour). A cell counts only once its `.done` exists; after a restart rerun the same command and finished cells
are skipped; at most the cell in flight is redone.

## Size (measured on a light cell, 15 GB cloud container)
Light (one-sweep) cell: 91 pieces, 48-bit root, 17.8k-box tree; modules peak 5-8 GB, tree module 11.2 GB / 10 min.
mmm cells sweep all three marks (grid ~32^3 per piece in c2720: 13.5 GB per module there): budget >= 24 GB free per
Lean job. Not yet measured here.

## Setup (once per checkout)
- `git fetch origin claude/project-thread-837y4h && git checkout FETCH_HEAD`; Lean as pinned; `lake exe cache get`.
- python3 (stdlib), bash, gzip, tar. Deposit not needed (the tables are in Lean).
- Env: `ATLAS=<checkout> R2820_ROOT=<persistent dir> R2820_WORK=<scratch dir>`; elan on PATH.
  Default R2820_ROOT is the project folder `board-1215-sidework/BB7-rootb/c2820`.

## Hand-back
The `$R2820_ROOT/cells/` tree (markers + `mods/*.tgz`), as a tarball on the PC results branch or in the project
folder. Report counts of `.done` / `.fail` per file and type; send the log of any `.fail`.
