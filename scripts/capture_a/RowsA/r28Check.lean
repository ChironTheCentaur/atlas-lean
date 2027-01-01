/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r28Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r28Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.2-0.3.json`
(sha256 `16e9ace0c662856d44a96de47ef30bb53afc86a8a343d005b28060130d6516a5`):
`CheckAC` for its parameters `cellPQ 27`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r28bnd : engBnd r28PZ r28SC r28E < 2 ^ (90 - 1) := by decide +kernel

theorem r28zs : zsB r28E = true := by decide +kernel

theorem r28side : sideOK false r28E = true := by decide +kernel

theorem r28fits : RowFits cell27Q r28PZ r28SC r28E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r28zs
  refine ⟨by norm_num [PZ.fits, cell27Q, r28PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell27Q, r28SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.2-0.3.json`.** -/
theorem r28check : CheckAC (cellPQ 27) r28E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r28dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r28psd0
  have p1 := upto_succ p0 r28psd1
  have p2 := upto_succ p1 r28psd2
  have p3 := upto_succ p2 r28psd3
  have p4 := upto_succ p3 r28psd4
  have p5 := upto_succ p4 r28psd5
  have p6 := upto_succ p5 r28psd6
  have p7 := upto_succ p6 r28psd7
  have p8 := upto_succ p7 r28psd8
  have p9 := upto_succ p8 r28psd9
  have p10 := upto_succ p9 r28psd10
  have p11 := upto_succ p10 r28psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r28tiles_ok
  exact checkAC_of_fast 90 91 36 50000000000000000000 580022079246 _ r28offS r28cv (cellPQ 27)
    r28PZ r28SC r28E r28Ml r28V r28fits (by norm_num) (by norm_num) r28cv_eq
    r28offS_eq r28bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r28SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨27, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r28side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
