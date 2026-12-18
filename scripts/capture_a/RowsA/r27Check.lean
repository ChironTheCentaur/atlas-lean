/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r27Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r27Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.16-0.2.json`
(sha256 `b84701b55260ae0d2992dc4f510240900c2c8d407884b5d7c50e3bbfd888a3dc`):
`CheckAC` for its parameters `cellPQ 26`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r27bnd : engBnd r27PZ r27SC r27E < 2 ^ (91 - 1) := by decide +kernel

theorem r27zs : zsB r27E = true := by decide +kernel

theorem r27side : sideOK false r27E = true := by decide +kernel

theorem r27fits : RowFits cell26Q r27PZ r27SC r27E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r27zs
  refine ⟨by norm_num [PZ.fits, cell26Q, r27PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell26Q, r27SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.16-0.2.json`.** -/
theorem r27check : CheckAC (cellPQ 26) r27E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r27dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r27psd0
  have p1 := upto_succ p0 r27psd1
  have p2 := upto_succ p1 r27psd2
  have p3 := upto_succ p2 r27psd3
  have p4 := upto_succ p3 r27psd4
  have p5 := upto_succ p4 r27psd5
  have p6 := upto_succ p5 r27psd6
  have p7 := upto_succ p6 r27psd7
  have p8 := upto_succ p7 r27psd8
  have p9 := upto_succ p8 r27psd9
  have p10 := upto_succ p9 r27psd10
  have p11 := upto_succ p10 r27psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r27tiles_ok
  exact checkAC_of_fast 91 92 36 50000000000000000000 835015592526 _ r27offS r27cv (cellPQ 26)
    r27PZ r27SC r27E r27Ml r27V r27fits (by norm_num) (by norm_num) r27cv_eq
    r27offS_eq r27bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r27SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨26, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r27side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
