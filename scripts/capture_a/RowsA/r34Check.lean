/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r34Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r34Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.019-0.04.json`
(sha256 `287351c67db32398cb15d4d189224bb0c80d756529e6f82d9529dba7f12892f2`):
`CheckAC` for its parameters `cellPQ 33`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r34bnd : engBnd r34PZ r34SC r34E < 2 ^ (91 - 1) := by decide +kernel

theorem r34zs : zsB r34E = true := by decide +kernel

theorem r34side : sideOK false r34E = true := by decide +kernel

theorem r34fits : RowFits cell33Q r34PZ r34SC r34E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r34zs
  refine ⟨by norm_num [PZ.fits, cell33Q, r34PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell33Q, r34SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.019-0.04.json`.** -/
theorem r34check : CheckAC (cellPQ 33) r34E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r34dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r34psd0
  have p1 := upto_succ p0 r34psd1
  have p2 := upto_succ p1 r34psd2
  have p3 := upto_succ p2 r34psd3
  have p4 := upto_succ p3 r34psd4
  have p5 := upto_succ p4 r34psd5
  have p6 := upto_succ p5 r34psd6
  have p7 := upto_succ p6 r34psd7
  have p8 := upto_succ p7 r34psd8
  have p9 := upto_succ p8 r34psd9
  have p10 := upto_succ p9 r34psd10
  have p11 := upto_succ p10 r34psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r34tiles_ok
  exact checkAC_of_fast 91 92 35 50000000000000000000 656334966640 _ r34offS r34cv (cellPQ 33)
    r34PZ r34SC r34E r34Ml r34V r34fits (by norm_num) (by norm_num) r34cv_eq
    r34offS_eq r34bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r34SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨33, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r34side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
