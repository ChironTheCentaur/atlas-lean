/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r20Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r20Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.06-0.065.json`
(sha256 `313060692c2b7bd178ad10a4ce537378bdd64286ca1706598fe974215422af7a`):
`CheckAC` for its parameters `cellPQ 19`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r20bnd : engBnd r20PZ r20SC r20E < 2 ^ (95 - 1) := by decide +kernel

theorem r20zs : zsB r20E = true := by decide +kernel

theorem r20side : sideOK false r20E = true := by decide +kernel

theorem r20fits : RowFits cell19Q r20PZ r20SC r20E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r20zs
  refine ⟨by norm_num [PZ.fits, cell19Q, r20PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell19Q, r20SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.06-0.065.json`.** -/
theorem r20check : CheckAC (cellPQ 19) r20E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r20dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r20psd0
  have p1 := upto_succ p0 r20psd1
  have p2 := upto_succ p1 r20psd2
  have p3 := upto_succ p2 r20psd3
  have p4 := upto_succ p3 r20psd4
  have p5 := upto_succ p4 r20psd5
  have p6 := upto_succ p5 r20psd6
  have p7 := upto_succ p6 r20psd7
  have p8 := upto_succ p7 r20psd8
  have p9 := upto_succ p8 r20psd9
  have p10 := upto_succ p9 r20psd10
  have p11 := upto_succ p10 r20psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r20tiles_ok
  exact checkAC_of_fast 95 96 33 50000000000000000000 812319762807 _ r20offS r20cv (cellPQ 19)
    r20PZ r20SC r20E r20Ml r20V r20fits (by norm_num) (by norm_num) r20cv_eq
    r20offS_eq r20bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r20SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨19, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r20side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
