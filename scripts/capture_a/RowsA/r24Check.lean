/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r24Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r24Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.09-0.1.json`
(sha256 `0ca0f49cd7108341c3a58bf2237d2fac6ee3ba1c2ca3e2188ea23552d97693c7`):
`CheckAC` for its parameters `cellPQ 23`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r24bnd : engBnd r24PZ r24SC r24E < 2 ^ (94 - 1) := by decide +kernel

theorem r24zs : zsB r24E = true := by decide +kernel

theorem r24side : sideOK false r24E = true := by decide +kernel

theorem r24fits : RowFits cell23Q r24PZ r24SC r24E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r24zs
  refine ⟨by norm_num [PZ.fits, cell23Q, r24PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell23Q, r24SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.09-0.1.json`.** -/
theorem r24check : CheckAC (cellPQ 23) r24E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r24dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r24psd0
  have p1 := upto_succ p0 r24psd1
  have p2 := upto_succ p1 r24psd2
  have p3 := upto_succ p2 r24psd3
  have p4 := upto_succ p3 r24psd4
  have p5 := upto_succ p4 r24psd5
  have p6 := upto_succ p5 r24psd6
  have p7 := upto_succ p6 r24psd7
  have p8 := upto_succ p7 r24psd8
  have p9 := upto_succ p8 r24psd9
  have p10 := upto_succ p9 r24psd10
  have p11 := upto_succ p10 r24psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r24tiles_ok
  exact checkAC_of_fast 94 95 34 50000000000000000000 975661886429 _ r24offS r24cv (cellPQ 23)
    r24PZ r24SC r24E r24Ml r24V r24fits (by norm_num) (by norm_num) r24cv_eq
    r24offS_eq r24bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r24SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨23, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r24side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
