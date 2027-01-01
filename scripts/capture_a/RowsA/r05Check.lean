/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r05
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r05Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r05Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.06-0.065.json`
(sha256 `85e97d5d74b4b8939ac61cf26e04f2ac8fab7e5f42a7152ec159fd2122c060e7`):
`CheckAC` for its parameters `cellPQ 4`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r05bnd : engBnd r05PZ r05SC r05E < 2 ^ (94 - 1) := by decide +kernel

theorem r05zs : zsB r05E = true := by decide +kernel

theorem r05side : sideOK false r05E = true := by decide +kernel

theorem r05fits : RowFits cell4Q r05PZ r05SC r05E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r05zs
  refine ⟨by norm_num [PZ.fits, cell4Q, r05PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell4Q, r05SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.06-0.065.json`.** -/
theorem r05check : CheckAC (cellPQ 4) r05E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r05dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r05psd0
  have p1 := upto_succ p0 r05psd1
  have p2 := upto_succ p1 r05psd2
  have p3 := upto_succ p2 r05psd3
  have p4 := upto_succ p3 r05psd4
  have p5 := upto_succ p4 r05psd5
  have p6 := upto_succ p5 r05psd6
  have p7 := upto_succ p6 r05psd7
  have p8 := upto_succ p7 r05psd8
  have p9 := upto_succ p8 r05psd9
  have p10 := upto_succ p9 r05psd10
  have p11 := upto_succ p10 r05psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r05tiles_ok
  exact checkAC_of_fast 94 95 34 50000000000000000000 891938757226 _ r05offS r05cv (cellPQ 4)
    r05PZ r05SC r05E r05Ml r05V r05fits (by norm_num) (by norm_num) r05cv_eq
    r05offS_eq r05bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r05SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨4, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r05side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
