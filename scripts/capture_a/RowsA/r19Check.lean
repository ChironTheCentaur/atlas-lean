/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.04-0.05.json`
(sha256 `ed4eb4a008f6cb36a88bb293bec91a6cd25362cee83f464aeebcc10b68ccd1f2`):
`CheckAC` for its parameters `cellPQ 18`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r19bnd : engBnd r19PZ r19SC r19E < 2 ^ (93 - 1) := by decide +kernel

theorem r19zs : zsB r19E = true := by decide +kernel

theorem r19side : sideOK false r19E = true := by decide +kernel

theorem r19fits : RowFits cell18Q r19PZ r19SC r19E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r19zs
  refine ⟨by norm_num [PZ.fits, cell18Q, r19PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell18Q, r19SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.04-0.05.json`.** -/
theorem r19check : CheckAC (cellPQ 18) r19E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r19dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r19psd0
  have p1 := upto_succ p0 r19psd1
  have p2 := upto_succ p1 r19psd2
  have p3 := upto_succ p2 r19psd3
  have p4 := upto_succ p3 r19psd4
  have p5 := upto_succ p4 r19psd5
  have p6 := upto_succ p5 r19psd6
  have p7 := upto_succ p6 r19psd7
  have p8 := upto_succ p7 r19psd8
  have p9 := upto_succ p8 r19psd9
  have p10 := upto_succ p9 r19psd10
  have p11 := upto_succ p10 r19psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r19tiles_ok
  exact checkAC_of_fast 93 94 34 50000000000000000000 724149886891 _ r19offS r19cv (cellPQ 18)
    r19PZ r19SC r19E r19Ml r19V r19fits (by norm_num) (by norm_num) r19cv_eq
    r19offS_eq r19bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r19SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨18, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r19side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
