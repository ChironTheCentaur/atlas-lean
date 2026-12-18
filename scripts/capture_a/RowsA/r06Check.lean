/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r06
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r06Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r06Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.065-0.07.json`
(sha256 `a21db4344ab7b3a636f0d4d77494d2f3c9efb2ff045a85c88553b6e7f7575bc4`):
`CheckAC` for its parameters `cellPQ 5`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r06bnd : engBnd r06PZ r06SC r06E < 2 ^ (94 - 1) := by decide +kernel

theorem r06zs : zsB r06E = true := by decide +kernel

theorem r06side : sideOK false r06E = true := by decide +kernel

theorem r06fits : RowFits cell5Q r06PZ r06SC r06E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r06zs
  refine ⟨by norm_num [PZ.fits, cell5Q, r06PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell5Q, r06SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.065-0.07.json`.** -/
theorem r06check : CheckAC (cellPQ 5) r06E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r06dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r06psd0
  have p1 := upto_succ p0 r06psd1
  have p2 := upto_succ p1 r06psd2
  have p3 := upto_succ p2 r06psd3
  have p4 := upto_succ p3 r06psd4
  have p5 := upto_succ p4 r06psd5
  have p6 := upto_succ p5 r06psd6
  have p7 := upto_succ p6 r06psd7
  have p8 := upto_succ p7 r06psd8
  have p9 := upto_succ p8 r06psd9
  have p10 := upto_succ p9 r06psd10
  have p11 := upto_succ p10 r06psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r06tiles_ok
  exact checkAC_of_fast 94 95 34 50000000000000000000 663544641902 _ r06offS r06cv (cellPQ 5)
    r06PZ r06SC r06E r06Ml r06V r06fits (by norm_num) (by norm_num) r06cv_eq
    r06offS_eq r06bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r06SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨5, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r06side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
