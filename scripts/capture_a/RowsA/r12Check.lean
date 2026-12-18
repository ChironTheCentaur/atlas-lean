/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r12Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r12Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.16-0.2.json`
(sha256 `7242908fbb1cc90217d081bca1e7ef87a67a9a6e6533325d84f3a31ea957c488`):
`CheckAC` for its parameters `cellPQ 11`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r12bnd : engBnd r12PZ r12SC r12E < 2 ^ (90 - 1) := by decide +kernel

theorem r12zs : zsB r12E = true := by decide +kernel

theorem r12side : sideOK false r12E = true := by decide +kernel

theorem r12fits : RowFits cell11Q r12PZ r12SC r12E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r12zs
  refine ⟨by norm_num [PZ.fits, cell11Q, r12PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell11Q, r12SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.16-0.2.json`.** -/
theorem r12check : CheckAC (cellPQ 11) r12E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r12dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r12psd0
  have p1 := upto_succ p0 r12psd1
  have p2 := upto_succ p1 r12psd2
  have p3 := upto_succ p2 r12psd3
  have p4 := upto_succ p3 r12psd4
  have p5 := upto_succ p4 r12psd5
  have p6 := upto_succ p5 r12psd6
  have p7 := upto_succ p6 r12psd7
  have p8 := upto_succ p7 r12psd8
  have p9 := upto_succ p8 r12psd9
  have p10 := upto_succ p9 r12psd10
  have p11 := upto_succ p10 r12psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r12tiles_ok
  exact checkAC_of_fast 90 91 36 50000000000000000000 599796600390 _ r12offS r12cv (cellPQ 11)
    r12PZ r12SC r12E r12Ml r12V r12fits (by norm_num) (by norm_num) r12cv_eq
    r12offS_eq r12bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r12SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨11, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r12side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
