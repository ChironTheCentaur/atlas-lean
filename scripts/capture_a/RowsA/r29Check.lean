/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r29Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r29Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.3-0.4624.json`
(sha256 `8e736c142b2aaa61432b408135164dd019e2d8fb8e3acd862316b6771ae574cb`):
`CheckAC` for its parameters `cellPQ 28`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r29bnd : engBnd r29PZ r29SC r29E < 2 ^ (88 - 1) := by decide +kernel

theorem r29zs : zsB r29E = true := by decide +kernel

theorem r29side : sideOK false r29E = true := by decide +kernel

theorem r29fits : RowFits cell28Q r29PZ r29SC r29E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r29zs
  refine ⟨by norm_num [PZ.fits, cell28Q, r29PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell28Q, r29SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.3-0.4624.json`.** -/
theorem r29check : CheckAC (cellPQ 28) r29E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r29dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r29psd0
  have p1 := upto_succ p0 r29psd1
  have p2 := upto_succ p1 r29psd2
  have p3 := upto_succ p2 r29psd3
  have p4 := upto_succ p3 r29psd4
  have p5 := upto_succ p4 r29psd5
  have p6 := upto_succ p5 r29psd6
  have p7 := upto_succ p6 r29psd7
  have p8 := upto_succ p7 r29psd8
  have p9 := upto_succ p8 r29psd9
  have p10 := upto_succ p9 r29psd10
  have p11 := upto_succ p10 r29psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r29tiles_ok
  exact checkAC_of_fast 88 89 36 50000000000000000000 591010743290 _ r29offS r29cv (cellPQ 28)
    r29PZ r29SC r29E r29Ml r29V r29fits (by norm_num) (by norm_num) r29cv_eq
    r29offS_eq r29bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r29SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨28, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r29side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
