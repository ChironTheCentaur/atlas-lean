/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r02
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r02Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r02Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.36-0.4096_a-0.015-0.04.json`
(sha256 `770e081e554b271c6105349e8191f17d70511354bb6d80874d64485e081c3eb0`):
`CheckAC` for its parameters `cellPQ 1`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r02bnd : engBnd r02PZ r02SC r02E < 2 ^ (92 - 1) := by decide +kernel

theorem r02zs : zsB r02E = true := by decide +kernel

theorem r02side : sideOK false r02E = true := by decide +kernel

theorem r02fits : RowFits cell1Q r02PZ r02SC r02E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r02zs
  refine ⟨by norm_num [PZ.fits, cell1Q, r02PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell1Q, r02SC]

/-- **`CheckAC` for the row `low_t-0.36-0.4096_a-0.015-0.04.json`.** -/
theorem r02check : CheckAC (cellPQ 1) r02E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r02dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r02psd0
  have p1 := upto_succ p0 r02psd1
  have p2 := upto_succ p1 r02psd2
  have p3 := upto_succ p2 r02psd3
  have p4 := upto_succ p3 r02psd4
  have p5 := upto_succ p4 r02psd5
  have p6 := upto_succ p5 r02psd6
  have p7 := upto_succ p6 r02psd7
  have p8 := upto_succ p7 r02psd8
  have p9 := upto_succ p8 r02psd9
  have p10 := upto_succ p9 r02psd10
  have p11 := upto_succ p10 r02psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r02tiles_ok
  exact checkAC_of_fast 92 93 35 50000000000000000000 878346671332 _ r02offS r02cv (cellPQ 1)
    r02PZ r02SC r02E r02Ml r02V r02fits (by norm_num) (by norm_num) r02cv_eq
    r02offS_eq r02bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r02SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨1, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r02side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
