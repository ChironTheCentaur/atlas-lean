/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r03
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r03Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r03Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.04-0.05.json`
(sha256 `1157c2450761a4883613bb896abb1dce0cc9d1c27004b440a1f520bc9a792db2`):
`CheckAC` for its parameters `cellPQ 2`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r03bnd : engBnd r03PZ r03SC r03E < 2 ^ (93 - 1) := by decide +kernel

theorem r03zs : zsB r03E = true := by decide +kernel

theorem r03side : sideOK false r03E = true := by decide +kernel

theorem r03fits : RowFits cell2Q r03PZ r03SC r03E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r03zs
  refine ⟨by norm_num [PZ.fits, cell2Q, r03PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell2Q, r03SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.04-0.05.json`.** -/
theorem r03check : CheckAC (cellPQ 2) r03E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r03dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r03psd0
  have p1 := upto_succ p0 r03psd1
  have p2 := upto_succ p1 r03psd2
  have p3 := upto_succ p2 r03psd3
  have p4 := upto_succ p3 r03psd4
  have p5 := upto_succ p4 r03psd5
  have p6 := upto_succ p5 r03psd6
  have p7 := upto_succ p6 r03psd7
  have p8 := upto_succ p7 r03psd8
  have p9 := upto_succ p8 r03psd9
  have p10 := upto_succ p9 r03psd10
  have p11 := upto_succ p10 r03psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r03tiles_ok
  exact checkAC_of_fast 93 94 34 50000000000000000000 842152539038 _ r03offS r03cv (cellPQ 2)
    r03PZ r03SC r03E r03Ml r03V r03fits (by norm_num) (by norm_num) r03cv_eq
    r03offS_eq r03bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r03SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨2, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r03side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
