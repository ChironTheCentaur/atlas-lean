/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r10Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r10Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.1-0.12.json`
(sha256 `e8ef33debd33f10f8e54c3f9dd1d51d359b3db936057e663f8ead76b32a8cbf7`):
`CheckAC` for its parameters `cellPQ 9`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r10bnd : engBnd r10PZ r10SC r10E < 2 ^ (91 - 1) := by decide +kernel

theorem r10zs : zsB r10E = true := by decide +kernel

theorem r10side : sideOK false r10E = true := by decide +kernel

theorem r10fits : RowFits cell9Q r10PZ r10SC r10E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r10zs
  refine ⟨by norm_num [PZ.fits, cell9Q, r10PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell9Q, r10SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.1-0.12.json`.** -/
theorem r10check : CheckAC (cellPQ 9) r10E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r10dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r10psd0
  have p1 := upto_succ p0 r10psd1
  have p2 := upto_succ p1 r10psd2
  have p3 := upto_succ p2 r10psd3
  have p4 := upto_succ p3 r10psd4
  have p5 := upto_succ p4 r10psd5
  have p6 := upto_succ p5 r10psd6
  have p7 := upto_succ p6 r10psd7
  have p8 := upto_succ p7 r10psd8
  have p9 := upto_succ p8 r10psd9
  have p10 := upto_succ p9 r10psd10
  have p11 := upto_succ p10 r10psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r10tiles_ok
  exact checkAC_of_fast 91 92 36 50000000000000000000 1079707025712 _ r10offS r10cv (cellPQ 9)
    r10PZ r10SC r10E r10Ml r10V r10fits (by norm_num) (by norm_num) r10cv_eq
    r10offS_eq r10bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r10SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨9, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r10side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
