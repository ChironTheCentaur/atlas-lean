/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r09
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r09Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r09Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.09-0.1.json`
(sha256 `e523fe8694f03d59bea15333c87ebbc252d5b56eb82afb8cadd94e407ec18c4a`):
`CheckAC` for its parameters `cellPQ 8`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r09bnd : engBnd r09PZ r09SC r09E < 2 ^ (92 - 1) := by decide +kernel

theorem r09zs : zsB r09E = true := by decide +kernel

theorem r09side : sideOK false r09E = true := by decide +kernel

theorem r09fits : RowFits cell8Q r09PZ r09SC r09E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r09zs
  refine ⟨by norm_num [PZ.fits, cell8Q, r09PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell8Q, r09SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.09-0.1.json`.** -/
theorem r09check : CheckAC (cellPQ 8) r09E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r09dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r09psd0
  have p1 := upto_succ p0 r09psd1
  have p2 := upto_succ p1 r09psd2
  have p3 := upto_succ p2 r09psd3
  have p4 := upto_succ p3 r09psd4
  have p5 := upto_succ p4 r09psd5
  have p6 := upto_succ p5 r09psd6
  have p7 := upto_succ p6 r09psd7
  have p8 := upto_succ p7 r09psd8
  have p9 := upto_succ p8 r09psd9
  have p10 := upto_succ p9 r09psd10
  have p11 := upto_succ p10 r09psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r09tiles_ok
  exact checkAC_of_fast 92 93 35 50000000000000000000 643218463392 _ r09offS r09cv (cellPQ 8)
    r09PZ r09SC r09E r09Ml r09V r09fits (by norm_num) (by norm_num) r09cv_eq
    r09offS_eq r09bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r09SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨8, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r09side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
