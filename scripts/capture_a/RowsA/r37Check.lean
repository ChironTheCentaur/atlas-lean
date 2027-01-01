/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r37Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r37Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.06-0.065.json`
(sha256 `aaf694ebd17fa443a1c709f53a465b3ffa75b6f281fb07642f1b0bcb111b10ad`):
`CheckAC` for its parameters `cellPQ 36`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r37bnd : engBnd r37PZ r37SC r37E < 2 ^ (93 - 1) := by decide +kernel

theorem r37zs : zsB r37E = true := by decide +kernel

theorem r37side : sideOK false r37E = true := by decide +kernel

theorem r37fits : RowFits cell36Q r37PZ r37SC r37E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r37zs
  refine ⟨by norm_num [PZ.fits, cell36Q, r37PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell36Q, r37SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.06-0.065.json`.** -/
theorem r37check : CheckAC (cellPQ 36) r37E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r37dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r37psd0
  have p1 := upto_succ p0 r37psd1
  have p2 := upto_succ p1 r37psd2
  have p3 := upto_succ p2 r37psd3
  have p4 := upto_succ p3 r37psd4
  have p5 := upto_succ p4 r37psd5
  have p6 := upto_succ p5 r37psd6
  have p7 := upto_succ p6 r37psd7
  have p8 := upto_succ p7 r37psd8
  have p9 := upto_succ p8 r37psd9
  have p10 := upto_succ p9 r37psd10
  have p11 := upto_succ p10 r37psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r37tiles_ok
  exact checkAC_of_fast 93 94 34 50000000000000000000 733577795783 _ r37offS r37cv (cellPQ 36)
    r37PZ r37SC r37E r37Ml r37V r37fits (by norm_num) (by norm_num) r37cv_eq
    r37offS_eq r37bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r37SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨36, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r37side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
