/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r40Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r40Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.075-0.08.json`
(sha256 `1039f532c9ff5ac85a1788a8e4dd8cc5850a4dd9326cbeb045aef98a201b6180`):
`CheckAC` for its parameters `cellPQ 39`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r40bnd : engBnd r40PZ r40SC r40E < 2 ^ (89 - 1) := by decide +kernel

theorem r40zs : zsB r40E = true := by decide +kernel

theorem r40side : sideOK false r40E = true := by decide +kernel

theorem r40fits : RowFits cell39Q r40PZ r40SC r40E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r40zs
  refine ⟨by norm_num [PZ.fits, cell39Q, r40PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell39Q, r40SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.075-0.08.json`.** -/
theorem r40check : CheckAC (cellPQ 39) r40E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r40dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r40psd0
  have p1 := upto_succ p0 r40psd1
  have p2 := upto_succ p1 r40psd2
  have p3 := upto_succ p2 r40psd3
  have p4 := upto_succ p3 r40psd4
  have p5 := upto_succ p4 r40psd5
  have p6 := upto_succ p5 r40psd6
  have p7 := upto_succ p6 r40psd7
  have p8 := upto_succ p7 r40psd8
  have p9 := upto_succ p8 r40psd9
  have p10 := upto_succ p9 r40psd10
  have p11 := upto_succ p10 r40psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r40tiles_ok
  exact checkAC_of_fast 89 90 36 50000000000000000000 788894179689 _ r40offS r40cv (cellPQ 39)
    r40PZ r40SC r40E r40Ml r40V r40fits (by norm_num) (by norm_num) r40cv_eq
    r40offS_eq r40bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r40SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨39, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r40side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
