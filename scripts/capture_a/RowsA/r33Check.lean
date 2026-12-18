/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r33Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r33Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4489-0.4624_a-0.075-0.08.json`
(sha256 `3125e894fb6e7e528091f4fb6e9df512a8e4e1cd198e675458bed6dcad27d0e4`):
`CheckAC` for its parameters `cellPQ 32`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r33bnd : engBnd r33PZ r33SC r33E < 2 ^ (94 - 1) := by decide +kernel

theorem r33zs : zsB r33E = true := by decide +kernel

theorem r33side : sideOK false r33E = true := by decide +kernel

theorem r33fits : RowFits cell32Q r33PZ r33SC r33E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r33zs
  refine ⟨by norm_num [PZ.fits, cell32Q, r33PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell32Q, r33SC]

/-- **`CheckAC` for the row `low_t-0.4489-0.4624_a-0.075-0.08.json`.** -/
theorem r33check : CheckAC (cellPQ 32) r33E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r33dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r33psd0
  have p1 := upto_succ p0 r33psd1
  have p2 := upto_succ p1 r33psd2
  have p3 := upto_succ p2 r33psd3
  have p4 := upto_succ p3 r33psd4
  have p5 := upto_succ p4 r33psd5
  have p6 := upto_succ p5 r33psd6
  have p7 := upto_succ p6 r33psd7
  have p8 := upto_succ p7 r33psd8
  have p9 := upto_succ p8 r33psd9
  have p10 := upto_succ p9 r33psd10
  have p11 := upto_succ p10 r33psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r33tiles_ok
  exact checkAC_of_fast 94 95 35 200000000000000000000 805697876713 _ r33offS r33cv (cellPQ 32)
    r33PZ r33SC r33E r33Ml r33V r33fits (by norm_num) (by norm_num) r33cv_eq
    r33offS_eq r33bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r33SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨32, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r33side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
