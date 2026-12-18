/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r11Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r11Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.12-0.16.json`
(sha256 `14ddd1d0a1b33ed66791fac723cac1aa16d61512639f698343d364c3e8be15ee`):
`CheckAC` for its parameters `cellPQ 10`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r11bnd : engBnd r11PZ r11SC r11E < 2 ^ (91 - 1) := by decide +kernel

theorem r11zs : zsB r11E = true := by decide +kernel

theorem r11side : sideOK false r11E = true := by decide +kernel

theorem r11fits : RowFits cell10Q r11PZ r11SC r11E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r11zs
  refine ⟨by norm_num [PZ.fits, cell10Q, r11PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell10Q, r11SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.12-0.16.json`.** -/
theorem r11check : CheckAC (cellPQ 10) r11E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r11dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r11psd0
  have p1 := upto_succ p0 r11psd1
  have p2 := upto_succ p1 r11psd2
  have p3 := upto_succ p2 r11psd3
  have p4 := upto_succ p3 r11psd4
  have p5 := upto_succ p4 r11psd5
  have p6 := upto_succ p5 r11psd6
  have p7 := upto_succ p6 r11psd7
  have p8 := upto_succ p7 r11psd8
  have p9 := upto_succ p8 r11psd9
  have p10 := upto_succ p9 r11psd10
  have p11 := upto_succ p10 r11psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r11tiles_ok
  exact checkAC_of_fast 91 92 36 50000000000000000000 868904682781 _ r11offS r11cv (cellPQ 10)
    r11PZ r11SC r11E r11Ml r11V r11fits (by norm_num) (by norm_num) r11cv_eq
    r11offS_eq r11bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r11SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨10, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r11side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
