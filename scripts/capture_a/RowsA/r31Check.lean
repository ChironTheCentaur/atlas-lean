/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r31Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r31Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4356-0.4489_a-0.0775-0.08.json`
(sha256 `3a38c55e8e72db3a5f4333c499c92c587dbd328ba832bba409bab739b975aaf6`):
`CheckAC` for its parameters `cellPQ 30`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r31bnd : engBnd r31PZ r31SC r31E < 2 ^ (97 - 1) := by decide +kernel

theorem r31zs : zsB r31E = true := by decide +kernel

theorem r31side : sideOK false r31E = true := by decide +kernel

theorem r31fits : RowFits cell30Q r31PZ r31SC r31E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r31zs
  refine ⟨by norm_num [PZ.fits, cell30Q, r31PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell30Q, r31SC]

/-- **`CheckAC` for the row `low_t-0.4356-0.4489_a-0.0775-0.08.json`.** -/
theorem r31check : CheckAC (cellPQ 30) r31E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r31dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r31psd0
  have p1 := upto_succ p0 r31psd1
  have p2 := upto_succ p1 r31psd2
  have p3 := upto_succ p2 r31psd3
  have p4 := upto_succ p3 r31psd4
  have p5 := upto_succ p4 r31psd5
  have p6 := upto_succ p5 r31psd6
  have p7 := upto_succ p6 r31psd7
  have p8 := upto_succ p7 r31psd8
  have p9 := upto_succ p8 r31psd9
  have p10 := upto_succ p9 r31psd10
  have p11 := upto_succ p10 r31psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r31tiles_ok
  exact checkAC_of_fast 97 98 33 200000000000000000000 568927845902 _ r31offS r31cv (cellPQ 30)
    r31PZ r31SC r31E r31Ml r31V r31fits (by norm_num) (by norm_num) r31cv_eq
    r31offS_eq r31bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r31SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨30, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r31side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
