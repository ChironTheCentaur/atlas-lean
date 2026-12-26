/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r32Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r32Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4356-0.4624_a-0.05-0.06.json`
(sha256 `1014a1ec7c1bf1b20f02bf1aa45bdaaac70ce4739ea096654883c3fa52db259b`):
`CheckAC` for its parameters `cellPQ 31`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r32bnd : engBnd r32PZ r32SC r32E < 2 ^ (93 - 1) := by decide +kernel

theorem r32zs : zsB r32E = true := by decide +kernel

theorem r32side : sideOK false r32E = true := by decide +kernel

theorem r32fits : RowFits cell31Q r32PZ r32SC r32E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r32zs
  refine ⟨by norm_num [PZ.fits, cell31Q, r32PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell31Q, r32SC]

/-- **`CheckAC` for the row `low_t-0.4356-0.4624_a-0.05-0.06.json`.** -/
theorem r32check : CheckAC (cellPQ 31) r32E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r32dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r32psd0
  have p1 := upto_succ p0 r32psd1
  have p2 := upto_succ p1 r32psd2
  have p3 := upto_succ p2 r32psd3
  have p4 := upto_succ p3 r32psd4
  have p5 := upto_succ p4 r32psd5
  have p6 := upto_succ p5 r32psd6
  have p7 := upto_succ p6 r32psd7
  have p8 := upto_succ p7 r32psd8
  have p9 := upto_succ p8 r32psd9
  have p10 := upto_succ p9 r32psd10
  have p11 := upto_succ p10 r32psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r32tiles_ok
  exact checkAC_of_fast 93 94 34 50000000000000000000 732844587036 _ r32offS r32cv (cellPQ 31)
    r32PZ r32SC r32E r32Ml r32V r32fits (by norm_num) (by norm_num) r32cv_eq
    r32offS_eq r32bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r32SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨31, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r32side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
