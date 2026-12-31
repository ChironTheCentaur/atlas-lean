# The 37 PC_KEEP cells of c2820, built in the cloud (2026-12-27)

The PC never built them (jsd 837y4h `c2820_big/PC_KEEP.txt`, 37 lines; disjoint from the 951-record ledger, union 988).
Lists (lines `FILE TYPE CID [EGROUP]`), set-checked: their union equals PC_KEEP.txt, no cell twice.

| lists | cells | what | settings | expected |
|---|---|---|---|---|
| pk_mmm_1..7 | 14 | type-000 three-free `T000_mmm` | EGROUP 2.1e8 in the list, 14 GB swap | sibling m7 T000_mmm_j012_c0: 9,466 s, peak 13.7 GB + 7 GB swap, longest module 3,238 s (HANDOFF_C2820_MMM.md) |
| pk_box_1..4 | 11 | full-box `*_000_jn` | `R2820_MAXBOXES=3000000` | UNMEASURED: search passes 200k boxes; sibling m8 T011_000_jn_c0 built 347 s at 5.0 GB |
| pk_tight_1..4 | 12 | near-tight `.big` (did not close at 60k boxes) | `R2820_MAXBOXES=3000000` | UNMEASURED; siblings in other files 300-1,100 s at 5-7 GB |

Setup and run as in `BB7-rootb/HANDOFF_C2820_MMM.md` (atlas-lean 837y4h at b8650dfd2+, 14 GB swapfile, your own
jaswal-sp4-data branch checked out at /home/user/jsd), but run this runner, from this kit:

```
cd /home/user/atlas-lean   # the 837y4h checkout
R2820_MAXBOXES=3000000 nohup bash <kit>/scripts/jaswal_c2820_rows/pckeep/big_rerun_pk.sh <kit>/scripts/jaswal_c2820_rows/pckeep/pk_<list>.txt /home/user/jsd >> /home/user/wb/run.log 2>&1 &
```
(R2820_MAXBOXES only matters for box/tight lists.) `big_rerun_pk.sh` = 837y4h `big_rerun.sh` plus the box cap and a
`CELL ...` line per cell; the generator kit is `$ATLAS/scripts/jaswal_rootb_cut`. Each finished cell is a ledger record in
the project folder (`BB7-rootb/c2820/ledger/<writer>.jsonl`) and a batch tar on your branch (MOVED.txt line). Report
OK/FAIL counts, your branch and tip, your writer id. A FAIL or a 137 on every try: report it with its log, it goes to
the PC. A box/tight search over 1 h: report it (restart rule).

## Searches side by side, builds one at a time (2026-12-28, for the PC's long near-tight / full-box cells)

`R2820_PHASE=gen` runs only the dump and the box search of each listed cell (`cell_driver_pk.py --gen-only`): it
writes `<R2820_WORK>/cells/<F>_<T>/<base>.lean` + `.json` and a marker `<base>.gen.ok` (sha256 of the dump chunk and
of the generated module), and no ledger record. Several gen lanes (one list each, same ATLAS and R2820_WORK) can run
at once: the search is one core and ~100 MB. A restarted gen lane skips cells whose marker already matches.
`R2820_PHASE=build` then runs split + build + ledger + move per cell, reusing the search when the marker matches
(`REUSE-GEN` in the log); if the marker is missing or the files differ it searches first, as before.
`R2820_NOPURGE=1` skips purge.py, so outputs stay for the pack step or a local assembly.
Tested (`test_phase.sh`, one real cell m6 111 T111_000_jn_c0, isolated ROOT/WORK, local origin): PHASE=all vs
gen + gen (0 s, no search) + build: equal module sha256 sets and equal box stats; a line appended to the generated
module after gen -> build prints "gen.ok does not match" and searches again (same sha as the reference).

## _T modules side by side (2026-12-28): R2820_TPAR=N
`cell_driver_pk.py` builds through `build_par.sh`. Default (R2820_TPAR unset or 1) it is exactly the kit's
build_seq.sh. With N>1 every run of consecutive _T modules (they import only the cell's _D and the shared cut tables,
never each other) is built in chunks of N, one `lake build` per chunk under one memslot reservation of N x 6 GB
(5 GB heavy), capped at R2820_MEMBUDGET; a chunk killed for memory falls back to one at a time. A rerun skips finished
modules (lake). Other modules stay one at a time. Note: build_seq.sh's exit status is 1 on success, so build_par.sh
checks each module's own " rc=0 " line instead.
Tested (`test_build_par.sh`, real cell m8 000 T000_00h_jn_c0, sources sha-checked against its ledger record, _D + 14
_T, 4-core 15 GB box): one at a time 675 s; N=2 376 s, 7 chunks; sha256 of all 15 .olean + 15 .c identical; rerun 73 s
(nothing rebuilt); a planted type error in _T5 -> exit 1, its chunk's lines rc=1, the Lean error printed.
On the PC (24 cores): R2820_TPAR=4..6 with R2820_MEMBUDGET set to the RAM the lane may use.

## Parallel box search (GEN_PAR)

`gen_fexcut_par.py` is the 28-20 generator (`scripts/jaswal_rootb_cut/gen_fexcut.py` at 21f31b449, the one
`R2820_GEN` points at) with one change: `GEN_PAR=N` (default 1 = the original code path) walks the top levels of the box tree as `search()` would, searches each open box at that depth in one of N
worker processes, and puts the subtrees back in place. A successful search writes the same out.lean byte for byte;
only `--maxboxes` changes meaning (a cap per subtree, not for the whole search). To use it on the PC: copy the
generator dir, replace its gen_fexcut.py with this file, point `R2820_GEN` at the copy, export `GEN_PAR`.
`test_gen_par.sh GEN DUMP CID F T` checks original vs GEN_PAR=1 vs GEN_PAR=4 (identical out.lean + stats) and a
planted wrong merge (must differ). 12-28: PASS on F28_20_m6 111 T111_000_jn_c0 (57 subtrees, 15 s -> 6 s); the
GEN_PAR=4 output also equals that cell's ledger out_sha fcae0a50ade9.

Adaptive split (12-28, after the PC saw 2 of 8 workers do all the work at a fixed depth 6/12 on a deep narrow
tree): with no GEN_PAR_DEPTH the split depth is the smallest at which at least GEN_PAR_SUBS (default 16*N) boxes are
still open, up to GEN_PAR_MAXD (40); workers take subtrees one at a time. GEN_PAR_DEPTH=d still fixes it. The
chosen depth and subtree count go to stderr. test_gen_par.sh PASS again (adaptive, and GEN_PAR_DEPTH=3).

### GEN_PAR checkpoint and per-subtree report (12-29)
`GEN_PAR_CKPT=<dir>` writes each finished subtree to `<dir>/<i>.json` (path, tree, stats). A rerun reuses a saved
subtree only if its stored path equals the path at that index and its `fail` is 0. So a restart loses only the subtrees
in flight, and a rerun with a larger `--maxboxes` redoes only the capped subtrees. stderr gets one line per subtree:
`SUB i path boxes N fail N maxdepth N sec N`. The `fail` count lumps the depth limit together with the box cap: once the
cap is hit, every open box after it counts as a fail. test_gen_par.sh also checks the checkpoint: a fresh run, a full reuse,
and a planted wrong path that must not be reused.

### --wextra (12-29)
`--wextra K` adds K bits to every field (cfg W = Br + max(shape) + 2 + K; the default 0 leaves output byte-identical).
This makes room for M leaves whose multiplier has a large denominator: leafM needs T = den·O + num·(K−O) < 2^(W−1), so
den is limited to about 2^(W−B−2). Pair it with a larger --Cm. Lean's `Cfg.Good` only asks B + n + 2 ≤ W, and a tree
that checks at width W also checks at any larger width, so subtrees checkpointed at the old width stay valid.
The Lean build is still the check.

### split_cell_tsplit.py (12-29)
This is a patch of jaswal_rootb_cut/split_cell.py (a86cead63d86be0a). With `R2820_TSPLIT=1`, the tree is no longer
kept in `<M>_D`. Each leaf chunk `t_<p>` goes into the `_T` module that holds `hchk_<p>`. The internal node defs and
`tr_ch` go into the assembly module. Without the flag the output is identical to the original's. Check:
`python3 -I check_split_names.py <split dir> <reference split dir>` confirms that every t_/x_/y_/hchk_ name used is
defined in the module or one it imports, and that the declaration multiset equals the reference. Last line PASS/FAIL.
A planted move of one leaf def into the wrong _T module FAILs.
