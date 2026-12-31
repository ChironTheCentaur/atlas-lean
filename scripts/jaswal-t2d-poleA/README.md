# c2624 `pA` (tabA pole slices): generators and gate

Generators for the 15 tabA pole files (deposit kind `pole-26-24-counts`) of `Cert2624F2.pA : CertAF`.
Copies of the T2d generators from #889 plus:

* `gen_scalars_A.py DEP OUT.lean [cap|count]`: caps, below, and every count condition (forms b and d)
  of the 15 files. Plants: `cap` (file 1 w[0][0] + 1e-6, red at `A1_caps`), `count` (file 4 first
  d count q = 1/2, red at `A4_cnt2`).
* `gen_pairs_t2d.py`: the probe uses linear-time copies of `Ulist`/`zq`/`row*`; output identical to the
  original on c241 (`cmp`), 8 s instead of > 46 min on tabA file 1.

`Audit.lean` / `audit.out`: 10/10 audited constants on `[propext, Classical.choice, Quot.sound]`;
`audit_plant.out`: a planted `sorry` reports `[sorryAx]`.

Done here: Data (15), Psd (15), Scalars (all files), pair rows of file 1, `CountRows.markedData_counts`
(several counts on one pair row), `CountCells` (trapezoid cell lemmas). Not done: pair rows of files
2-15 (files 4-15 need the piecewise C.5(b) row), triple cut cells, per-file glue and `certAF_of`.
