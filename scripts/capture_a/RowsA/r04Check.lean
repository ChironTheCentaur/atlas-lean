/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r04
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r04Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r04Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.05-0.06.json`
(sha256 `fb2bf633600ca149e836a7feabcf46b0c3855e4fcc63a11bb895029ce3c35c4d`):
`CheckAC` for its parameters `cellPQ 3`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r04bnd : engBnd r04PZ r04SC r04E < 2 ^ (95 - 1) := by decide +kernel

theorem r04zs : zsB r04E = true := by decide +kernel

theorem r04side : sideOK false r04E = true := by decide +kernel

theorem r04fits : RowFits cell3Q r04PZ r04SC r04E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r04zs
  refine ⟨by norm_num [PZ.fits, cell3Q, r04PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell3Q, r04SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.05-0.06.json`.** -/
theorem r04check : CheckAC (cellPQ 3) r04E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r04dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r04psd0
  have p1 := upto_succ p0 r04psd1
  have p2 := upto_succ p1 r04psd2
  have p3 := upto_succ p2 r04psd3
  have p4 := upto_succ p3 r04psd4
  have p5 := upto_succ p4 r04psd5
  have p6 := upto_succ p5 r04psd6
  have p7 := upto_succ p6 r04psd7
  have p8 := upto_succ p7 r04psd8
  have p9 := upto_succ p8 r04psd9
  have p10 := upto_succ p9 r04psd10
  have p11 := upto_succ p10 r04psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r04tiles_ok
  exact checkAC_of_fast 95 96 33 50000000000000000000 621043469958 _ r04offS r04cv (cellPQ 3)
    r04PZ r04SC r04E r04Ml r04V r04fits (by norm_num) (by norm_num) r04cv_eq
    r04offS_eq r04bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r04SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨3, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r04side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
