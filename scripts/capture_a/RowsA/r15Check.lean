/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r15Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r15Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.3844-0.4096_a-0.07-0.075.json`
(sha256 `06059785c90023c851f329a1107692e86fab2d8e6c06d75bed669fff505c3293`):
`CheckAC` for its parameters `cellPQ 14`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r15bnd : engBnd r15PZ r15SC r15E < 2 ^ (92 - 1) := by decide +kernel

theorem r15zs : zsB r15E = true := by decide +kernel

theorem r15side : sideOK false r15E = true := by decide +kernel

theorem r15fits : RowFits cell14Q r15PZ r15SC r15E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r15zs
  refine ⟨by norm_num [PZ.fits, cell14Q, r15PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell14Q, r15SC]

/-- **`CheckAC` for the row `low_t-0.3844-0.4096_a-0.07-0.075.json`.** -/
theorem r15check : CheckAC (cellPQ 14) r15E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r15dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r15psd0
  have p1 := upto_succ p0 r15psd1
  have p2 := upto_succ p1 r15psd2
  have p3 := upto_succ p2 r15psd3
  have p4 := upto_succ p3 r15psd4
  have p5 := upto_succ p4 r15psd5
  have p6 := upto_succ p5 r15psd6
  have p7 := upto_succ p6 r15psd7
  have p8 := upto_succ p7 r15psd8
  have p9 := upto_succ p8 r15psd9
  have p10 := upto_succ p9 r15psd10
  have p11 := upto_succ p10 r15psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r15tiles_ok
  exact checkAC_of_fast 92 93 35 50000000000000000000 665643146725 _ r15offS r15cv (cellPQ 14)
    r15PZ r15SC r15E r15Ml r15V r15fits (by norm_num) (by norm_num) r15cv_eq
    r15offS_eq r15bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r15SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨14, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r15side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
