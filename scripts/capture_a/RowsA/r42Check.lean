/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r42Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r42Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.085-0.09.json`
(sha256 `2658be9166c0730dcb01ee62915d7f2e8ed11188259ffb42be7a5222edf697c5`):
`CheckAC` for its parameters `cellPQ 41`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r42bnd : engBnd r42PZ r42SC r42E < 2 ^ (90 - 1) := by decide +kernel

theorem r42zs : zsB r42E = true := by decide +kernel

theorem r42side : sideOK false r42E = true := by decide +kernel

theorem r42fits : RowFits cell41Q r42PZ r42SC r42E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r42zs
  refine ⟨by norm_num [PZ.fits, cell41Q, r42PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell41Q, r42SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.085-0.09.json`.** -/
theorem r42check : CheckAC (cellPQ 41) r42E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r42dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r42psd0
  have p1 := upto_succ p0 r42psd1
  have p2 := upto_succ p1 r42psd2
  have p3 := upto_succ p2 r42psd3
  have p4 := upto_succ p3 r42psd4
  have p5 := upto_succ p4 r42psd5
  have p6 := upto_succ p5 r42psd6
  have p7 := upto_succ p6 r42psd7
  have p8 := upto_succ p7 r42psd8
  have p9 := upto_succ p8 r42psd9
  have p10 := upto_succ p9 r42psd10
  have p11 := upto_succ p10 r42psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r42tiles_ok
  exact checkAC_of_fast 90 91 36 50000000000000000000 985527796021 _ r42offS r42cv (cellPQ 41)
    r42PZ r42SC r42E r42Ml r42V r42fits (by norm_num) (by norm_num) r42cv_eq
    r42offS_eq r42bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r42SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨41, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r42side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
