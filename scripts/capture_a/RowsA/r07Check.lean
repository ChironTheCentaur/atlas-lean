/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r07
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r07Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r07Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.075-0.08.json`
(sha256 `aee2d22bab0797385d25329513ce46af4e8b5b3e77586f9de076e7e59a78d46e`):
`CheckAC` for its parameters `cellPQ 6`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r07bnd : engBnd r07PZ r07SC r07E < 2 ^ (95 - 1) := by decide +kernel

theorem r07zs : zsB r07E = true := by decide +kernel

theorem r07side : sideOK false r07E = true := by decide +kernel

theorem r07fits : RowFits cell6Q r07PZ r07SC r07E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r07zs
  refine ⟨by norm_num [PZ.fits, cell6Q, r07PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell6Q, r07SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.075-0.08.json`.** -/
theorem r07check : CheckAC (cellPQ 6) r07E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r07dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r07psd0
  have p1 := upto_succ p0 r07psd1
  have p2 := upto_succ p1 r07psd2
  have p3 := upto_succ p2 r07psd3
  have p4 := upto_succ p3 r07psd4
  have p5 := upto_succ p4 r07psd5
  have p6 := upto_succ p5 r07psd6
  have p7 := upto_succ p6 r07psd7
  have p8 := upto_succ p7 r07psd8
  have p9 := upto_succ p8 r07psd9
  have p10 := upto_succ p9 r07psd10
  have p11 := upto_succ p10 r07psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r07tiles_ok
  exact checkAC_of_fast 95 96 34 50000000000000000000 879517544808 _ r07offS r07cv (cellPQ 6)
    r07PZ r07SC r07E r07Ml r07V r07fits (by norm_num) (by norm_num) r07cv_eq
    r07offS_eq r07bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r07SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨6, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r07side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
