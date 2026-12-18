/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r08
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r08Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r08Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.08-0.09.json`
(sha256 `1a996d8404f13682457d3bf6586fdc767b430103485a8346c79d6659c0852351`):
`CheckAC` for its parameters `cellPQ 7`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r08bnd : engBnd r08PZ r08SC r08E < 2 ^ (92 - 1) := by decide +kernel

theorem r08zs : zsB r08E = true := by decide +kernel

theorem r08side : sideOK false r08E = true := by decide +kernel

theorem r08fits : RowFits cell7Q r08PZ r08SC r08E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r08zs
  refine ⟨by norm_num [PZ.fits, cell7Q, r08PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell7Q, r08SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.08-0.09.json`.** -/
theorem r08check : CheckAC (cellPQ 7) r08E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r08dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r08psd0
  have p1 := upto_succ p0 r08psd1
  have p2 := upto_succ p1 r08psd2
  have p3 := upto_succ p2 r08psd3
  have p4 := upto_succ p3 r08psd4
  have p5 := upto_succ p4 r08psd5
  have p6 := upto_succ p5 r08psd6
  have p7 := upto_succ p6 r08psd7
  have p8 := upto_succ p7 r08psd8
  have p9 := upto_succ p8 r08psd9
  have p10 := upto_succ p9 r08psd10
  have p11 := upto_succ p10 r08psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r08tiles_ok
  exact checkAC_of_fast 92 93 35 50000000000000000000 767624211039 _ r08offS r08cv (cellPQ 7)
    r08PZ r08SC r08E r08Ml r08V r08fits (by norm_num) (by norm_num) r08cv_eq
    r08offS_eq r08bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r08SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨7, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r08side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
