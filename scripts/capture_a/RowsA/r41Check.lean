/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r41Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r41Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.08-0.085.json`
(sha256 `3d1bf4ca71d67dd2ccc1b58416909ccc9f375014bd9be45817aa5f0a20478395`):
`CheckAC` for its parameters `cellPQ 40`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r41bnd : engBnd r41PZ r41SC r41E < 2 ^ (90 - 1) := by decide +kernel

theorem r41zs : zsB r41E = true := by decide +kernel

theorem r41side : sideOK false r41E = true := by decide +kernel

theorem r41fits : RowFits cell40Q r41PZ r41SC r41E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r41zs
  refine ⟨by norm_num [PZ.fits, cell40Q, r41PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell40Q, r41SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.08-0.085.json`.** -/
theorem r41check : CheckAC (cellPQ 40) r41E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r41dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r41psd0
  have p1 := upto_succ p0 r41psd1
  have p2 := upto_succ p1 r41psd2
  have p3 := upto_succ p2 r41psd3
  have p4 := upto_succ p3 r41psd4
  have p5 := upto_succ p4 r41psd5
  have p6 := upto_succ p5 r41psd6
  have p7 := upto_succ p6 r41psd7
  have p8 := upto_succ p7 r41psd8
  have p9 := upto_succ p8 r41psd9
  have p10 := upto_succ p9 r41psd10
  have p11 := upto_succ p10 r41psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r41tiles_ok
  exact checkAC_of_fast 90 91 36 50000000000000000000 927965511957 _ r41offS r41cv (cellPQ 40)
    r41PZ r41SC r41E r41Ml r41V r41fits (by norm_num) (by norm_num) r41cv_eq
    r41offS_eq r41bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r41SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨40, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r41side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
