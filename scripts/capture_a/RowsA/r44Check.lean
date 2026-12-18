/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r44Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r44Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.1-0.12.json`
(sha256 `82fbf8b2fd5d5ce4185a08c917facf039837af520b3eb5729884ad49e07e88ee`):
`CheckAC` for its parameters `cellPQ 43`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r44bnd : engBnd r44PZ r44SC r44E < 2 ^ (92 - 1) := by decide +kernel

theorem r44zs : zsB r44E = true := by decide +kernel

theorem r44side : sideOK false r44E = true := by decide +kernel

theorem r44fits : RowFits cell43Q r44PZ r44SC r44E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r44zs
  refine ⟨by norm_num [PZ.fits, cell43Q, r44PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell43Q, r44SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.1-0.12.json`.** -/
theorem r44check : CheckAC (cellPQ 43) r44E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r44dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r44psd0
  have p1 := upto_succ p0 r44psd1
  have p2 := upto_succ p1 r44psd2
  have p3 := upto_succ p2 r44psd3
  have p4 := upto_succ p3 r44psd4
  have p5 := upto_succ p4 r44psd5
  have p6 := upto_succ p5 r44psd6
  have p7 := upto_succ p6 r44psd7
  have p8 := upto_succ p7 r44psd8
  have p9 := upto_succ p8 r44psd9
  have p10 := upto_succ p9 r44psd10
  have p11 := upto_succ p10 r44psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r44tiles_ok
  exact checkAC_of_fast 92 93 35 50000000000000000000 967882119582 _ r44offS r44cv (cellPQ 43)
    r44PZ r44SC r44E r44Ml r44V r44fits (by norm_num) (by norm_num) r44cv_eq
    r44offS_eq r44bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r44SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨43, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r44side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
