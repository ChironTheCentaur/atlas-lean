/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r16Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r16Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4356_a-0.05-0.06.json`
(sha256 `8eefbc2a2ac3d37de239bca1d287c55c3fa706c6087c216af86d83a96c30cf8c`):
`CheckAC` for its parameters `cellPQ 15`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r16bnd : engBnd r16PZ r16SC r16E < 2 ^ (94 - 1) := by decide +kernel

theorem r16zs : zsB r16E = true := by decide +kernel

theorem r16side : sideOK false r16E = true := by decide +kernel

theorem r16fits : RowFits cell15Q r16PZ r16SC r16E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r16zs
  refine ⟨by norm_num [PZ.fits, cell15Q, r16PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell15Q, r16SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4356_a-0.05-0.06.json`.** -/
theorem r16check : CheckAC (cellPQ 15) r16E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r16dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r16psd0
  have p1 := upto_succ p0 r16psd1
  have p2 := upto_succ p1 r16psd2
  have p3 := upto_succ p2 r16psd3
  have p4 := upto_succ p3 r16psd4
  have p5 := upto_succ p4 r16psd5
  have p6 := upto_succ p5 r16psd6
  have p7 := upto_succ p6 r16psd7
  have p8 := upto_succ p7 r16psd8
  have p9 := upto_succ p8 r16psd9
  have p10 := upto_succ p9 r16psd10
  have p11 := upto_succ p10 r16psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r16tiles_ok
  exact checkAC_of_fast 94 95 34 50000000000000000000 870424004492 _ r16offS r16cv (cellPQ 15)
    r16PZ r16SC r16E r16Ml r16V r16fits (by norm_num) (by norm_num) r16cv_eq
    r16offS_eq r16bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r16SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨15, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r16side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
