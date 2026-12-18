/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r22Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r22Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.07-0.075.json`
(sha256 `85737fad364505fe52f0ee3de336954e4f6ec63b2e2f0c812388e81aba94c1fc`):
`CheckAC` for its parameters `cellPQ 21`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r22bnd : engBnd r22PZ r22SC r22E < 2 ^ (95 - 1) := by decide +kernel

theorem r22zs : zsB r22E = true := by decide +kernel

theorem r22side : sideOK false r22E = true := by decide +kernel

theorem r22fits : RowFits cell21Q r22PZ r22SC r22E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r22zs
  refine ⟨by norm_num [PZ.fits, cell21Q, r22PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell21Q, r22SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.07-0.075.json`.** -/
theorem r22check : CheckAC (cellPQ 21) r22E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r22dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r22psd0
  have p1 := upto_succ p0 r22psd1
  have p2 := upto_succ p1 r22psd2
  have p3 := upto_succ p2 r22psd3
  have p4 := upto_succ p3 r22psd4
  have p5 := upto_succ p4 r22psd5
  have p6 := upto_succ p5 r22psd6
  have p7 := upto_succ p6 r22psd7
  have p8 := upto_succ p7 r22psd8
  have p9 := upto_succ p8 r22psd9
  have p10 := upto_succ p9 r22psd10
  have p11 := upto_succ p10 r22psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r22tiles_ok
  exact checkAC_of_fast 95 96 33 50000000000000000000 755275072727 _ r22offS r22cv (cellPQ 21)
    r22PZ r22SC r22E r22Ml r22V r22fits (by norm_num) (by norm_num) r22cv_eq
    r22offS_eq r22bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r22SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨21, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r22side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
