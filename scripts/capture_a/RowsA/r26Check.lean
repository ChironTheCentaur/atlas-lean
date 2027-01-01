/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r26Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r26Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.12-0.16.json`
(sha256 `555636ec567c1d0bd9cec1e7c5ebc26d03c66bc28806b4f1182294c1d4d33f64`):
`CheckAC` for its parameters `cellPQ 25`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r26bnd : engBnd r26PZ r26SC r26E < 2 ^ (92 - 1) := by decide +kernel

theorem r26zs : zsB r26E = true := by decide +kernel

theorem r26side : sideOK false r26E = true := by decide +kernel

theorem r26fits : RowFits cell25Q r26PZ r26SC r26E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r26zs
  refine ⟨by norm_num [PZ.fits, cell25Q, r26PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell25Q, r26SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.12-0.16.json`.** -/
theorem r26check : CheckAC (cellPQ 25) r26E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r26dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r26psd0
  have p1 := upto_succ p0 r26psd1
  have p2 := upto_succ p1 r26psd2
  have p3 := upto_succ p2 r26psd3
  have p4 := upto_succ p3 r26psd4
  have p5 := upto_succ p4 r26psd5
  have p6 := upto_succ p5 r26psd6
  have p7 := upto_succ p6 r26psd7
  have p8 := upto_succ p7 r26psd8
  have p9 := upto_succ p8 r26psd9
  have p10 := upto_succ p9 r26psd10
  have p11 := upto_succ p10 r26psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r26tiles_ok
  exact checkAC_of_fast 92 93 35 50000000000000000000 760893500482 _ r26offS r26cv (cellPQ 25)
    r26PZ r26SC r26E r26Ml r26V r26fits (by norm_num) (by norm_num) r26cv_eq
    r26offS_eq r26bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r26SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨25, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r26side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
