/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r25Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r25Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.1-0.12.json`
(sha256 `ffc590d89681a686d6c69bf7bf3f31a9915aa08e0feec36b090c710dbde22a10`):
`CheckAC` for its parameters `cellPQ 24`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r25bnd : engBnd r25PZ r25SC r25E < 2 ^ (93 - 1) := by decide +kernel

theorem r25zs : zsB r25E = true := by decide +kernel

theorem r25side : sideOK false r25E = true := by decide +kernel

theorem r25fits : RowFits cell24Q r25PZ r25SC r25E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r25zs
  refine ⟨by norm_num [PZ.fits, cell24Q, r25PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell24Q, r25SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.1-0.12.json`.** -/
theorem r25check : CheckAC (cellPQ 24) r25E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r25dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r25psd0
  have p1 := upto_succ p0 r25psd1
  have p2 := upto_succ p1 r25psd2
  have p3 := upto_succ p2 r25psd3
  have p4 := upto_succ p3 r25psd4
  have p5 := upto_succ p4 r25psd5
  have p6 := upto_succ p5 r25psd6
  have p7 := upto_succ p6 r25psd7
  have p8 := upto_succ p7 r25psd8
  have p9 := upto_succ p8 r25psd9
  have p10 := upto_succ p9 r25psd10
  have p11 := upto_succ p10 r25psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r25tiles_ok
  exact checkAC_of_fast 93 94 34 50000000000000000000 562052950112 _ r25offS r25cv (cellPQ 24)
    r25PZ r25SC r25E r25Ml r25V r25fits (by norm_num) (by norm_num) r25cv_eq
    r25offS_eq r25bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r25SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨24, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r25side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
