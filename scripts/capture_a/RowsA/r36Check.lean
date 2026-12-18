/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r36Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r36Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.05-0.06.json`
(sha256 `e2b8dbb359090c24994274fed5c845c9d39e84f5da7cce2d1c202b41c82a04d7`):
`CheckAC` for its parameters `cellPQ 35`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r36bnd : engBnd r36PZ r36SC r36E < 2 ^ (93 - 1) := by decide +kernel

theorem r36zs : zsB r36E = true := by decide +kernel

theorem r36side : sideOK false r36E = true := by decide +kernel

theorem r36fits : RowFits cell35Q r36PZ r36SC r36E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r36zs
  refine ⟨by norm_num [PZ.fits, cell35Q, r36PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell35Q, r36SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.05-0.06.json`.** -/
theorem r36check : CheckAC (cellPQ 35) r36E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r36dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r36psd0
  have p1 := upto_succ p0 r36psd1
  have p2 := upto_succ p1 r36psd2
  have p3 := upto_succ p2 r36psd3
  have p4 := upto_succ p3 r36psd4
  have p5 := upto_succ p4 r36psd5
  have p6 := upto_succ p5 r36psd6
  have p7 := upto_succ p6 r36psd7
  have p8 := upto_succ p7 r36psd8
  have p9 := upto_succ p8 r36psd9
  have p10 := upto_succ p9 r36psd10
  have p11 := upto_succ p10 r36psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r36tiles_ok
  exact checkAC_of_fast 93 94 34 50000000000000000000 730868733392 _ r36offS r36cv (cellPQ 35)
    r36PZ r36SC r36E r36Ml r36V r36fits (by norm_num) (by norm_num) r36cv_eq
    r36offS_eq r36bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r36SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨35, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r36side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
