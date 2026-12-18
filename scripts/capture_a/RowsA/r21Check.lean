/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r21Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r21Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.065-0.07.json`
(sha256 `7d6d22105d2dcf1f83115da7547702d8c1b755d3f64cd8ef16b033b62fa2c657`):
`CheckAC` for its parameters `cellPQ 20`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r21bnd : engBnd r21PZ r21SC r21E < 2 ^ (95 - 1) := by decide +kernel

theorem r21zs : zsB r21E = true := by decide +kernel

theorem r21side : sideOK false r21E = true := by decide +kernel

theorem r21fits : RowFits cell20Q r21PZ r21SC r21E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r21zs
  refine ⟨by norm_num [PZ.fits, cell20Q, r21PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell20Q, r21SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.065-0.07.json`.** -/
theorem r21check : CheckAC (cellPQ 20) r21E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r21dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r21psd0
  have p1 := upto_succ p0 r21psd1
  have p2 := upto_succ p1 r21psd2
  have p3 := upto_succ p2 r21psd3
  have p4 := upto_succ p3 r21psd4
  have p5 := upto_succ p4 r21psd5
  have p6 := upto_succ p5 r21psd6
  have p7 := upto_succ p6 r21psd7
  have p8 := upto_succ p7 r21psd8
  have p9 := upto_succ p8 r21psd9
  have p10 := upto_succ p9 r21psd10
  have p11 := upto_succ p10 r21psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r21tiles_ok
  exact checkAC_of_fast 95 96 33 50000000000000000000 793109167216 _ r21offS r21cv (cellPQ 20)
    r21PZ r21SC r21E r21Ml r21V r21fits (by norm_num) (by norm_num) r21cv_eq
    r21offS_eq r21bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r21SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨20, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r21side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
