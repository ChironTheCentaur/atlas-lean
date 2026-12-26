/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r45Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r45Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.12-0.16.json`
(sha256 `607e12bcb71bc61c1b1a7eb35e6db70a5c90126101aec6362fdad06e0551b16d`):
`CheckAC` for its parameters `cellPQ 44`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r45bnd : engBnd r45PZ r45SC r45E < 2 ^ (92 - 1) := by decide +kernel

theorem r45zs : zsB r45E = true := by decide +kernel

theorem r45side : sideOK false r45E = true := by decide +kernel

theorem r45fits : RowFits cell44Q r45PZ r45SC r45E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r45zs
  refine ⟨by norm_num [PZ.fits, cell44Q, r45PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell44Q, r45SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.12-0.16.json`.** -/
theorem r45check : CheckAC (cellPQ 44) r45E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r45dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r45psd0
  have p1 := upto_succ p0 r45psd1
  have p2 := upto_succ p1 r45psd2
  have p3 := upto_succ p2 r45psd3
  have p4 := upto_succ p3 r45psd4
  have p5 := upto_succ p4 r45psd5
  have p6 := upto_succ p5 r45psd6
  have p7 := upto_succ p6 r45psd7
  have p8 := upto_succ p7 r45psd8
  have p9 := upto_succ p8 r45psd9
  have p10 := upto_succ p9 r45psd10
  have p11 := upto_succ p10 r45psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r45tiles_ok
  exact checkAC_of_fast 92 93 35 50000000000000000000 916091592751 _ r45offS r45cv (cellPQ 44)
    r45PZ r45SC r45E r45Ml r45V r45fits (by norm_num) (by norm_num) r45cv_eq
    r45offS_eq r45bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r45SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨44, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r45side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
