# Cut cells for a T2b chord file whose mark box goes over 1

For `F27_24A_5` (`pairs/27-24/marked_2.20-2.22.json`): three marks of class 0 can add up to more than 1, and there the
row of type 000 is false. The charts with a mark at 0 stay box charts; the others are closed on `u0 + u1 + u2 <= 1`.

| file | does |
|---|---|
| `gen_cells.py H0 H1 H2 NS OUT --only CHARTS` | cells of the cut charts and the proof that they cover (plants `cover`, `bound`) |
| `cell_driver.py FILE TYPE [--shard K/N] [--big ..]` | dump, search, split, build and save each cell; skips finished ones |
| `DumpCell.lean.in` | prints a cell's exact Bernstein data from Lean |
| `gen_fexcut.py`, `split_cell.py` | the cell's certificate module, and its split into smaller modules (ladder cut kit, #1113) |
| `build_seq.sh`, `memslot.py` | one module at a time from a container-wide memory pool (#1138) |
| `gen_dispatch_cut.py FILE 000 OUT DEPOSIT SHA [--stub]` | `T000.bound`, same statement as `jaswal_t2b/gen_dispatch.py` |

Lean side: `Cases/Pairs/T2a/CutMix.lean` (`tripleBound_mix`, `cutOK_rowT`, vertex swaps), `T2b/Cut/<FILE>/{CutTab,C000}.lean`,
cell modules `T2b/Cut/<FILE>/K000_*`. Planted controls of a cell: `--plant leaf` and `--plant field`; both must FAIL.
