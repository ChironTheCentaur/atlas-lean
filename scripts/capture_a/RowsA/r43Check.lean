/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r43Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r43Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.09-0.1.json`
(sha256 `e6e11266b8b13dcf439ae5deb9014011aaf4931aa81cde6808b0b5d004bdc2ba`):
`CheckAC` for its parameters `cellPQ 42`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r43bnd : engBnd r43PZ r43SC r43E < 2 ^ (91 - 1) := by decide +kernel

theorem r43zs : zsB r43E = true := by decide +kernel

theorem r43side : sideOK false r43E = true := by decide +kernel

theorem r43fits : RowFits cell42Q r43PZ r43SC r43E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r43zs
  refine ⟨by norm_num [PZ.fits, cell42Q, r43PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell42Q, r43SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.09-0.1.json`.** -/
theorem r43check : CheckAC (cellPQ 42) r43E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r43dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r43psd0
  have p1 := upto_succ p0 r43psd1
  have p2 := upto_succ p1 r43psd2
  have p3 := upto_succ p2 r43psd3
  have p4 := upto_succ p3 r43psd4
  have p5 := upto_succ p4 r43psd5
  have p6 := upto_succ p5 r43psd6
  have p7 := upto_succ p6 r43psd7
  have p8 := upto_succ p7 r43psd8
  have p9 := upto_succ p8 r43psd9
  have p10 := upto_succ p9 r43psd10
  have p11 := upto_succ p10 r43psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r43tiles_ok
  exact checkAC_of_fast 91 92 35 50000000000000000000 861932265287 _ r43offS r43cv (cellPQ 42)
    r43PZ r43SC r43E r43Ml r43V r43fits (by norm_num) (by norm_num) r43cv_eq
    r43offS_eq r43bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r43SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨42, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r43side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
