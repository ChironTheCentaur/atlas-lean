/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r47Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r47Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.2-0.3.json`
(sha256 `e1ef098d6786178d06b8fc4fa27ed50cfff045afb2130876d618d3d0476e978d`):
`CheckAC` for its parameters `cellPQ 46`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r47bnd : engBnd r47PZ r47SC r47E < 2 ^ (91 - 1) := by decide +kernel

theorem r47zs : zsB r47E = true := by decide +kernel

theorem r47side : sideOK false r47E = true := by decide +kernel

theorem r47fits : RowFits cell46Q r47PZ r47SC r47E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r47zs
  refine ⟨by norm_num [PZ.fits, cell46Q, r47PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell46Q, r47SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.2-0.3.json`.** -/
theorem r47check : CheckAC (cellPQ 46) r47E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r47dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r47psd0
  have p1 := upto_succ p0 r47psd1
  have p2 := upto_succ p1 r47psd2
  have p3 := upto_succ p2 r47psd3
  have p4 := upto_succ p3 r47psd4
  have p5 := upto_succ p4 r47psd5
  have p6 := upto_succ p5 r47psd6
  have p7 := upto_succ p6 r47psd7
  have p8 := upto_succ p7 r47psd8
  have p9 := upto_succ p8 r47psd9
  have p10 := upto_succ p9 r47psd10
  have p11 := upto_succ p10 r47psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r47tiles_ok
  exact checkAC_of_fast 91 92 36 50000000000000000000 782861063118 _ r47offS r47cv (cellPQ 46)
    r47PZ r47SC r47E r47Ml r47V r47fits (by norm_num) (by norm_num) r47cv_eq
    r47offS_eq r47bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r47SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨46, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r47side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
