/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r39Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r39Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.07-0.075.json`
(sha256 `9bf3767b6d6488b2dc68dbc6743a126d3e48ef834b44b79e6cb9af153715bc8f`):
`CheckAC` for its parameters `cellPQ 38`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r39bnd : engBnd r39PZ r39SC r39E < 2 ^ (90 - 1) := by decide +kernel

theorem r39zs : zsB r39E = true := by decide +kernel

theorem r39side : sideOK false r39E = true := by decide +kernel

theorem r39fits : RowFits cell38Q r39PZ r39SC r39E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r39zs
  refine ⟨by norm_num [PZ.fits, cell38Q, r39PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell38Q, r39SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.07-0.075.json`.** -/
theorem r39check : CheckAC (cellPQ 38) r39E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r39dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r39psd0
  have p1 := upto_succ p0 r39psd1
  have p2 := upto_succ p1 r39psd2
  have p3 := upto_succ p2 r39psd3
  have p4 := upto_succ p3 r39psd4
  have p5 := upto_succ p4 r39psd5
  have p6 := upto_succ p5 r39psd6
  have p7 := upto_succ p6 r39psd7
  have p8 := upto_succ p7 r39psd8
  have p9 := upto_succ p8 r39psd9
  have p10 := upto_succ p9 r39psd10
  have p11 := upto_succ p10 r39psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r39tiles_ok
  exact checkAC_of_fast 90 91 36 50000000000000000000 1025023918221 _ r39offS r39cv (cellPQ 38)
    r39PZ r39SC r39E r39Ml r39V r39fits (by norm_num) (by norm_num) r39cv_eq
    r39offS_eq r39bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r39SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨38, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r39side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
