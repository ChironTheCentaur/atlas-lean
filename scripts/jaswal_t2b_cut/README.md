# Cut cells for a T2b chord file whose mark box goes over 1

For `F27_24A_5` (`pairs/27-24/marked_2.20-2.22.json`): three marks of class 0 can add up to more than 1, and there the
row of type 000 is false. The charts with a mark at 0 stay box charts; the others are closed on `u0 + u1 + u2 <= 1`.

| file | does |
|---|---|
| `init_file.py FILE CERTS` | sets up another file's `Cut/FILE` modules from the ones of `F27_24A_5` |
| `gen_cells.py H0 H1 H2 NS OUT --only CHARTS` | cells of the cut charts and the proof that they cover (plants `cover`, `bound`) |
| `cell_driver.py FILE TYPE [--shard K/N] [--big ..]` | dump, search, split, build and save each cell; skips finished ones |
| `DumpCell.lean.in` | prints a cell's exact Bernstein data from Lean |
| `gen_fexcut.py`, `split_cell.py` | the cell's certificate module, and its split into smaller modules (ladder cut kit, #1113) |
| `DumpSide.lean.in`, `cell_driver.py --side`, `gen_fexcut.py --side I` | the four `side_c*` cells that replace a chart with all three marks free and all sides tight |
| `build_seq.sh`, `memslot.py` | one module at a time from a container-wide memory pool (#1138) |
| `gen_dispatch_cut.py FILE 000 OUT DEPOSIT SHA [--stub]` | `T000.bound`, same statement as `jaswal_t2b/gen_dispatch.py` |

Lean side: `Cases/Pairs/T2a/CutMix.lean` (`tripleBound_mix`, `cutOK_rowT`, vertex swaps), `T2b/Cut/<FILE>/{CutTab,C000}.lean`,
cell modules `T2b/Cut/<FILE>/K000_*`. Planted controls of a cell: `--plant leaf` and `--plant field`; both must FAIL.

## Side cells: a chart with all marks free and all sides tight

In the marks `u0, u1, u2` such a cell has degree 28 per mark and its product modules run out of memory at 14 GB. In the sums
of marks `y_e = (u_i + u_j) / (2h)` each capped cosine is affine in one variable, so the degree is 15. The tree may use any
polynomial that is nonnegative on the domain, not only the Gram determinant (`T2a/FExSide.lean`, `row_le_of_piecesUX`).
Tables: `T2b/Cut/<FILE>/SideTab.lean`; assembly of the whole chart: `Side.lean`. Peak 5 GB, about 9 minutes per cell.

## Run note: type 000 of another file

For a file with `3 h > 1 > 2 h` for class 0 (`F28_24_5`, `F27_24B_2`, `F27_24B_3`, `F27_24B_4`; tables already committed).
`F27_24C` has `2 h > 1` and is refused. `CERTS` is the deposit's `certificates` folder.

1. Clone atlas-lean at `claude/project-thread-tis91d`, install elan, `lake exe cache get`. Install numpy.
2. New file only: `scripts/jaswal_t2b/gen_tab.sh FILE REL`, then `init_file.py FILE CERTS` (writes `Cut/FILE/{CutTab,SideTab,Side,C000}`).
3. `lake build` one at a time: `T2b.Triples.FILE.Tab`, then `T2b.Cut.FILE.{CutTab,SideTab,C000}`.
4. Four side cells: `cell_driver.py FILE 000 --side`. Ten others: `cell_driver.py FILE 000 --big skip` (`--shard K/N` to split them).
   Finished cells are saved in the project folder and skipped after a restart. Two builds at a time fit 14 GB (`memslot.py`).
5. The 10 box charts with a mark at 0: `scripts/jaswal_t2b/gen_chart.sh` for c00 c01 c02 c03 c06 c07 c08 c09 c16 c17 of `t000`
   (`gen_dispatch.py list t000` prints their `F J`), then build each, with its `_p*` and `_q*` parts first, one module per lake call.
6. `gen_dispatch_cut.py FILE 000 .../Triples/FILE/T000.lean REL SHA`, then build `Cut.FILE.Side` and `Triples.FILE.T000`.
7. Check `#print axioms ...T000.bound`: only `propext`, `Classical.choice`, `Quot.sound`. Plant once per file:
   `cell_driver.py FILE 000 --side --only T000_side_c2 --plant leaf`, then `--plant field`; both must FAIL. Never commit `*_leaf*`, `*_field*`.

## Types with unequal classes, or files with 2h > 1 (`gen_dispatch_cutg.py`)

`T2a/CutMixGen.lean` proves the vertex swaps, the empty charts and the reading of a box chart for any classes. For a type
whose box row fails somewhere (find where with `scan.py DEPOSIT REL SEED TYPE`, box charts):

1. `gen_dispatch_cutg.py FILE TYPE CERTS plan [--cutbox hhm_j1,..]` lists the box charts to reuse (same numbers as
   `scripts/jaswal_t2b/gen_dispatch.py`) and the cut charts; `--cutbox` names the charts that fail on the box.
2. `... cells` writes `Cut/FILE/C<TYPE>.lean`; build it; then `cell_driver.py FILE TYPE` proves the cells.
3. `... emit` writes `Triples/FILE/T<TYPE>.lean` with `bound` in the statement of `gen_dispatch.py`.
   Test it first with `OUT=/tmp/x.lean ... emit --stub` (every chart and cell a `sorry`).
4. If `mmm_j012` is a cut chart (F27_24C type 001), pass `--side` to all three and write `SideTab.lean`, `Side.lean` as in
   `Cut/F27_24C`: in `u0 + u1`, `u0 + k u2`, `u1 + k u2` (`k = w10 / w01`) every cosine depends on one variable. Then
   `cell_driver.py FILE TYPE --side`.

### F27_24C, types 000, 001, 011 (2h > 1)

`cutbox.txt` holds the `--cutbox` list of each file and type (from the scan). Search of all 63 cells closes; the four `side` cells
of type 001 are proved and committed. Left, per type T: `cell_driver.py F27_24C T --big skip`; the box charts that `plan` prints
(`gen_box.sh F27_24C T c00 ..`, then build each, parts `_p*`, `_q*` first); `emit` (001 with `--side`); build
`Cut.F27_24C.Side` (001) and `Triples.F27_24C.TT`; `#print axioms`; the two plants. `T000_0hm_j3_c0` needs the second rung (111,125 boxes).
