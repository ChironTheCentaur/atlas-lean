/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r17Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r17Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4356_a-0.075-0.08.json`
(sha256 `c75a482ca33655ffcbe6e60e8a493dbaaf657df518faab82e68b091780c0143e`):
`CheckAC` for its parameters `cellPQ 16`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r17bnd : engBnd r17PZ r17SC r17E < 2 ^ (92 - 1) := by decide +kernel

theorem r17zs : zsB r17E = true := by decide +kernel

theorem r17side : sideOK false r17E = true := by decide +kernel

theorem r17fits : RowFits cell16Q r17PZ r17SC r17E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r17zs
  refine ⟨by norm_num [PZ.fits, cell16Q, r17PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell16Q, r17SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4356_a-0.075-0.08.json`.** -/
theorem r17check : CheckAC (cellPQ 16) r17E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r17dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r17psd0
  have p1 := upto_succ p0 r17psd1
  have p2 := upto_succ p1 r17psd2
  have p3 := upto_succ p2 r17psd3
  have p4 := upto_succ p3 r17psd4
  have p5 := upto_succ p4 r17psd5
  have p6 := upto_succ p5 r17psd6
  have p7 := upto_succ p6 r17psd7
  have p8 := upto_succ p7 r17psd8
  have p9 := upto_succ p8 r17psd9
  have p10 := upto_succ p9 r17psd10
  have p11 := upto_succ p10 r17psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r17tiles_ok
  exact checkAC_of_fast 92 93 35 50000000000000000000 853682018511 _ r17offS r17cv (cellPQ 16)
    r17PZ r17SC r17E r17Ml r17V r17fits (by norm_num) (by norm_num) r17cv_eq
    r17offS_eq r17bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r17SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨16, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r17side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
