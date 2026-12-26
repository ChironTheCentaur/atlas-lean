/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r18Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r18Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4096-0.4624_a-0.017-0.04.json`
(sha256 `05402f6a48c5955a5782ed9ca023d1d11e03d0945cac5186655180c29042448c`):
`CheckAC` for its parameters `cellPQ 17`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r18bnd : engBnd r18PZ r18SC r18E < 2 ^ (92 - 1) := by decide +kernel

theorem r18zs : zsB r18E = true := by decide +kernel

theorem r18side : sideOK false r18E = true := by decide +kernel

theorem r18fits : RowFits cell17Q r18PZ r18SC r18E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r18zs
  refine ⟨by norm_num [PZ.fits, cell17Q, r18PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell17Q, r18SC]

/-- **`CheckAC` for the row `low_t-0.4096-0.4624_a-0.017-0.04.json`.** -/
theorem r18check : CheckAC (cellPQ 17) r18E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r18dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r18psd0
  have p1 := upto_succ p0 r18psd1
  have p2 := upto_succ p1 r18psd2
  have p3 := upto_succ p2 r18psd3
  have p4 := upto_succ p3 r18psd4
  have p5 := upto_succ p4 r18psd5
  have p6 := upto_succ p5 r18psd6
  have p7 := upto_succ p6 r18psd7
  have p8 := upto_succ p7 r18psd8
  have p9 := upto_succ p8 r18psd9
  have p10 := upto_succ p9 r18psd10
  have p11 := upto_succ p10 r18psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r18tiles_ok
  exact checkAC_of_fast 92 93 35 50000000000000000000 852637675059 _ r18offS r18cv (cellPQ 17)
    r18PZ r18SC r18E r18Ml r18V r18fits (by norm_num) (by norm_num) r18cv_eq
    r18offS_eq r18bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r18SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨17, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r18side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
