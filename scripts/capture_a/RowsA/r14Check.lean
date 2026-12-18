/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r14Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r14Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.3-0.4096.json`
(sha256 `f8060c93f2d930dc623989d819177ee4d878663edc8107f459cea6165deb716c`):
`CheckAC` for its parameters `cellPQ 13`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r14bnd : engBnd r14PZ r14SC r14E < 2 ^ (88 - 1) := by decide +kernel

theorem r14zs : zsB r14E = true := by decide +kernel

theorem r14side : sideOK false r14E = true := by decide +kernel

theorem r14fits : RowFits cell13Q r14PZ r14SC r14E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r14zs
  refine ⟨by norm_num [PZ.fits, cell13Q, r14PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell13Q, r14SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.3-0.4096.json`.** -/
theorem r14check : CheckAC (cellPQ 13) r14E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r14dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r14psd0
  have p1 := upto_succ p0 r14psd1
  have p2 := upto_succ p1 r14psd2
  have p3 := upto_succ p2 r14psd3
  have p4 := upto_succ p3 r14psd4
  have p5 := upto_succ p4 r14psd5
  have p6 := upto_succ p5 r14psd6
  have p7 := upto_succ p6 r14psd7
  have p8 := upto_succ p7 r14psd8
  have p9 := upto_succ p8 r14psd9
  have p10 := upto_succ p9 r14psd10
  have p11 := upto_succ p10 r14psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r14tiles_ok
  exact checkAC_of_fast 88 91 37 50000000000000000000 979409633947 _ r14offS r14cv (cellPQ 13)
    r14PZ r14SC r14E r14Ml r14V r14fits (by norm_num) (by norm_num) r14cv_eq
    r14offS_eq r14bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r14SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨13, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r14side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
