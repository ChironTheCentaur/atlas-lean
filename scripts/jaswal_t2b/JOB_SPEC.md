# Jaswal T2b chart job (c2824 / c2724): spec for the PC queue

Branch: `claude/project-thread-00yfzc` of atlas-lean (draft PR #1025, base #902 with #869 merged in).
Everything below is in `scripts/jaswal_t2b/`.

## Split (so nothing is built twice)
File order is `chord_files.tsv`.
- **Cloud thread** ("Prove Jaswal cases c2824 and c2724"): F27_24A_1, F27_24A_2, F27_24A_3, F27_24A_4, F27_24A_5, F27_24B_1.
- **PC**: F28_24_1 .. F28_24_6, F27_24C, F27_24B_4, F27_24B_3, F27_24B_2 (from the end of the list).
Rebalance only by message between the two threads.
Files whose top-3 h sum is > 1 (F28_24_5, F27_24A_5, F27_24B_2..4, F27_24C) will have some box charts that FAIL
(gen status FAIL, no module). List them; they go to the cut-cell route (c2720 thread) and are not retried.

## Size
Canonical charts per file (the driver reads the triple types from the Data module): F27_24A_* 88 (t000 16, t001 36,
t011 36); F28_24_* and F27_24C 104 (+ t111 16); F27_24B_* (three classes, cls3) 223 (t000 16, t001 36, t002 36,
t012 63, t022 36, t122 36). In total about 1,750 charts. Measured on F27_24A_1: gen 2-7 min (Python tree search
plus one Lean probe), build 3-6 min, 5-8 GB peak per Lean job. Run one Lean job at a time per 16 GB (LEAN_LOCK);
on a bigger machine run one driver per file in parallel, each with its own LEAN_LOCK and ~8 GB headroom.

## Setup (once)
- Lean as pinned by the branch (`lean-toolchain`), `lake exe cache get`, then build the shared modules
  `lake build MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Systems` (and `...T2b.Systems3` for cls3 files)
  `MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExBridge MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut`
  (the Tab and chart probes import both).
- Deposit: certificates of doi:10.5281/zenodo.25255648 unpacked; set `CERTS=<dir>/certificates`.
- python3 (stdlib only) for gen_chart_fex / gen_tab_fex; gen_pairs_box needs the deposit's python env (`D4PY`).
- Env: `ATLAS=<atlas-lean checkout> WORK=<dir with these scripts> GEN=<same dir> RUNS=<persistent dir> LEAN_LOCK=<lock file>`.
  Put bmod.sh, gen_chart.sh, gen_pairs.sh, gen_tab.sh, files.tsv in WORK; `mkdir WORK/logs`.

## Per file MOD (REL = column 2 of chord_files.tsv)
1. `bash gen_pairs.sh MOD REL`, then `bash bmod.sh MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Pairs.PMOD`
   (F27_24A_1: 199 s, 7.6 GB).
2. `bash gen_tab.sh MOD REL`, then build `...Cases.Pairs.T2b.Triples.MOD.Tab` (22 s).
3. `python3 driver.py MOD` (all triple types of the file). Restart-proof: state in RUNS/MOD/state.jsonl, modules tarred to
   RUNS/MOD/modules.tgz every 10 builds. After any restart rerun the same command; it skips charts already built
   on the same file hash, and gen FAILs.
4. Push the new `Triples/MOD/*.lean` to the branch (or hand over the tgz) and report OK / FAIL counts per triple type.

Data and Psd modules for all 16 files, Systems (two-class files) and Systems3 (cls3 files, needs Layout3) are
already on the branch (Psd F27_24A_1: 111 s, 11.4 GB).
The cloud thread writes the dispatch and assembly modules once a file's charts are all built.
