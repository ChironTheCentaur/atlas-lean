/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r23Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r23Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.08-0.09.json`
(sha256 `922e22836b8fee1f97291de88b74a55ca2a8908c0fff6aeab764d0062ed90206`):
`CheckAC` for its parameters `cellPQ 22`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r23bnd : engBnd r23PZ r23SC r23E < 2 ^ (95 - 1) := by decide +kernel

theorem r23zs : zsB r23E = true := by decide +kernel

theorem r23side : sideOK false r23E = true := by decide +kernel

theorem r23fits : RowFits cell22Q r23PZ r23SC r23E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r23zs
  refine ⟨by norm_num [PZ.fits, cell22Q, r23PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell22Q, r23SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.08-0.09.json`.** -/
theorem r23check : CheckAC (cellPQ 22) r23E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r23dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r23psd0
  have p1 := upto_succ p0 r23psd1
  have p2 := upto_succ p1 r23psd2
  have p3 := upto_succ p2 r23psd3
  have p4 := upto_succ p3 r23psd4
  have p5 := upto_succ p4 r23psd5
  have p6 := upto_succ p5 r23psd6
  have p7 := upto_succ p6 r23psd7
  have p8 := upto_succ p7 r23psd8
  have p9 := upto_succ p8 r23psd9
  have p10 := upto_succ p9 r23psd10
  have p11 := upto_succ p10 r23psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r23tiles_ok
  exact checkAC_of_fast 95 96 33 50000000000000000000 566036528032 _ r23offS r23cv (cellPQ 22)
    r23PZ r23SC r23E r23Ml r23V r23fits (by norm_num) (by norm_num) r23cv_eq
    r23offS_eq r23bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r23SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨22, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r23side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
