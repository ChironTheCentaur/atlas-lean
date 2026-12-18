/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r46Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r46Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.16-0.2.json`
(sha256 `0ce0b7db882b544da213c249d40c73f5b89ed9702d4bb675f0672a85629b9625`):
`CheckAC` for its parameters `cellPQ 45`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r46bnd : engBnd r46PZ r46SC r46E < 2 ^ (91 - 1) := by decide +kernel

theorem r46zs : zsB r46E = true := by decide +kernel

theorem r46side : sideOK false r46E = true := by decide +kernel

theorem r46fits : RowFits cell45Q r46PZ r46SC r46E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r46zs
  refine ⟨by norm_num [PZ.fits, cell45Q, r46PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell45Q, r46SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.16-0.2.json`.** -/
theorem r46check : CheckAC (cellPQ 45) r46E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r46dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r46psd0
  have p1 := upto_succ p0 r46psd1
  have p2 := upto_succ p1 r46psd2
  have p3 := upto_succ p2 r46psd3
  have p4 := upto_succ p3 r46psd4
  have p5 := upto_succ p4 r46psd5
  have p6 := upto_succ p5 r46psd6
  have p7 := upto_succ p6 r46psd7
  have p8 := upto_succ p7 r46psd8
  have p9 := upto_succ p8 r46psd9
  have p10 := upto_succ p9 r46psd10
  have p11 := upto_succ p10 r46psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r46tiles_ok
  exact checkAC_of_fast 91 92 36 50000000000000000000 909386334450 _ r46offS r46cv (cellPQ 45)
    r46PZ r46SC r46E r46Ml r46V r46fits (by norm_num) (by norm_num) r46cv_eq
    r46offS_eq r46bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r46SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨45, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r46side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
