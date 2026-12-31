# Jaswal ladder cut files: triple charts on cut cells

Scope: the triple rows of the four **cut-domain** ladder files of the Jaswal deposit whose triple rows are those of
the base form: `ladders/N22/m3.json`, `N22/m4.json` (kind ladder-N22, checked by the deposit's `marked.py` itself),
`N23/m3.json`, `N23/m4.json` (kind ladder-N23; `check_triple_rows.py` shows their triple rows equal the base
checker's, so the data module reads their base fields, `gen_data.py --triples-only`). "Cut" means the mark caps
`ū` of some triple sum past 1, so a box chart would cover marks outside the statement's domain and can fail there
(the c2720 lesson); the cells follow the cut `u₀ + u₁ + u₂ ≤ 1`.

Not in scope: N22 m5 (marked-root form, lem:root(b): its further block adds triple terms, so its triple rows are
not the base ones; it needs a FormData extension first); the pair rows of all these files (thread "Build Jaswal
ladder pair rows").

## Route

The c2720 cut engine (`T2a/FExCut.lean`, `scripts/jaswal_t2a_cut/`, branch `claude/project-thread-sgoqlv`), with only
paths and namespaces changed:

- `prep_cut.sh N m [--triples-only]`: data module + FastTab (the box kit's `prep_file.sh`), `CutTab.lean`
  (`gen_cuttab.py`: encoding primes, `bq`, `wq`, `L`, pieces, and a system `sysC` with the file's classes and marks,
  which is all `cellOK_of_cutPieces` asks of a system), and one cell table per triple type (`gen_cells.py`, the
  BB7-T2d part 4 generator: Fourier–Motzkin cells at the type's marks and a `Cover` proof). Copied generator
  reproduces `T2a/Cut/L000.lean` byte for byte.
- `dump_driver.sh NAME TYPE`: Lean prints each cell's Bernstein data (24-cell chunks, ~330 MB gz per chunk).
- `cell_driver.py NAME TYPE`: per cell, `gen_fexcut.py` -> `split_cell.py` -> `build_seq.sh` (one Lean process at a
  time), marker `<cid>.done` with the sha256 of every module, modules kept as `mods/<cid>.tgz`.
- `run_all.sh BIG NAME...`: both, for every type; rerun to resume.

Each cell proves `cell : ∀ z ∈ [0,1]³, 0 ≤ gram(chartXC …) → 0 ≤ Σ (pieces t J cl).ev z`, i.e. the per-cell
hypothesis of `TripleCut.tripleBound_rowT_cut`. The per-type assembly (cells + `Cover` -> `TripleBound`) is the
same as c2720's and is written once the cells are built.

## Changes against the c2720 copies

- `gen_fexcut.py`: `--tabns` / `--opens` (ladder namespaces), `maxHeartbeats 0` (the assembly's `hp` case split
  ran past 200000 on a 37-piece cell), and `hps` by `with_unfolding_all rfl` (plain `rfl` does not unfold the
  ladder pieces' Rat arithmetic in the elaborator; measured on N22 m4 `T000_00m_j0_c0`).
- Engine: Legendre closed forms extended from `k ≤ 14` to `k ≤ 15` (`legData 15`, `Hk_closed`, bounds `nr ≤ 16`)
  because N22 m3 has degree 15.

## Sizes (cells per type 000/001/011/111; three-sweep `mmm` cells in brackets)

| file | cells | three-sweep |
|---|---|---|
| N22 m3 (ū = 1, 1) | 80 / 80 / 80 / 80 = 320 | 4/4/4/4 = 16 |
| N22 m4 | 88 / 88 / 91 / 91 = 358 | 6/9/9/9 = 33 |
| N23 m3 | 88 / 88 / 91 / 91 = 358 | 6/9/9/9 = 33 |
| N23 m4 | 63 / 63 / 88 / 88 = 302 | 1/1/6/6 = 14 |

Measured (15 GB cloud, 4 cores): N22 m4 `T000_00m_j0_c0` (one sweep, 37 pieces, 6,181-box tree): 40 modules,
16.5 min, peak 6.2 GB; `cell` depends on `[propext, Classical.choice, Quot.sound]`.
