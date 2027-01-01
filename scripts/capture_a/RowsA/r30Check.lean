/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r30Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r30Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4356-0.4489_a-0.075-0.0775.json`
(sha256 `6acb20b9157c207b2f32090700d86bcd758f46ae37afadc825012327a0fafff2`):
`CheckAC` for its parameters `cellPQ 29`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r30bnd : engBnd r30PZ r30SC r30E < 2 ^ (94 - 1) := by decide +kernel

theorem r30zs : zsB r30E = true := by decide +kernel

theorem r30side : sideOK false r30E = true := by decide +kernel

theorem r30fits : RowFits cell29Q r30PZ r30SC r30E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r30zs
  refine ⟨by norm_num [PZ.fits, cell29Q, r30PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell29Q, r30SC]

/-- **`CheckAC` for the row `low_t-0.4356-0.4489_a-0.075-0.0775.json`.** -/
theorem r30check : CheckAC (cellPQ 29) r30E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r30dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r30psd0
  have p1 := upto_succ p0 r30psd1
  have p2 := upto_succ p1 r30psd2
  have p3 := upto_succ p2 r30psd3
  have p4 := upto_succ p3 r30psd4
  have p5 := upto_succ p4 r30psd5
  have p6 := upto_succ p5 r30psd6
  have p7 := upto_succ p6 r30psd7
  have p8 := upto_succ p7 r30psd8
  have p9 := upto_succ p8 r30psd9
  have p10 := upto_succ p9 r30psd10
  have p11 := upto_succ p10 r30psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r30tiles_ok
  exact checkAC_of_fast 94 95 35 200000000000000000000 770700275297 _ r30offS r30cv (cellPQ 29)
    r30PZ r30SC r30E r30Ml r30V r30fits (by norm_num) (by norm_num) r30cv_eq
    r30offS_eq r30bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r30SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨29, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r30side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
