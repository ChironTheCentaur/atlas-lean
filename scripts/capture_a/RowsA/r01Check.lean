/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r01
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r01Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r01Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.3844_a-0.07-0.075.json`
(sha256 `039d7ed0190ecf8c985e5ecb6756c9716a37e21bbd80fb744b56fb02a5d4a4b2`):
`CheckAC` for its parameters `cellPQ 0`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r01bnd : engBnd r01PZ r01SC r01E < 2 ^ (91 - 1) := by decide +kernel

theorem r01zs : zsB r01E = true := by decide +kernel

theorem r01side : sideOK false r01E = true := by decide +kernel

theorem r01fits : RowFits cell0Q r01PZ r01SC r01E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r01zs
  refine ⟨by norm_num [PZ.fits, cell0Q, r01PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell0Q, r01SC]

/-- **`CheckAC` for the row `low_t-0.36-0.3844_a-0.07-0.075.json`.** -/
theorem r01check : CheckAC (cellPQ 0) r01E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r01dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r01psd0
  have p1 := upto_succ p0 r01psd1
  have p2 := upto_succ p1 r01psd2
  have p3 := upto_succ p2 r01psd3
  have p4 := upto_succ p3 r01psd4
  have p5 := upto_succ p4 r01psd5
  have p6 := upto_succ p5 r01psd6
  have p7 := upto_succ p6 r01psd7
  have p8 := upto_succ p7 r01psd8
  have p9 := upto_succ p8 r01psd9
  have p10 := upto_succ p9 r01psd10
  have p11 := upto_succ p10 r01psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r01tiles_ok
  exact checkAC_of_fast 91 92 36 50000000000000000000 971775647831 _ r01offS r01cv (cellPQ 0)
    r01PZ r01SC r01E r01Ml r01V r01fits (by norm_num) (by norm_num) r01cv_eq
    r01offS_eq r01bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r01SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨0, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r01side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
