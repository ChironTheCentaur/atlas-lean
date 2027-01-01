/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r35Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r35Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.04-0.05.json`
(sha256 `1a04f3560c2d34496bdd455683d6c31337830c20d179b430ab427e54002d9342`):
`CheckAC` for its parameters `cellPQ 34`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r35bnd : engBnd r35PZ r35SC r35E < 2 ^ (93 - 1) := by decide +kernel

theorem r35zs : zsB r35E = true := by decide +kernel

theorem r35side : sideOK false r35E = true := by decide +kernel

theorem r35fits : RowFits cell34Q r35PZ r35SC r35E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r35zs
  refine ⟨by norm_num [PZ.fits, cell34Q, r35PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell34Q, r35SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.04-0.05.json`.** -/
theorem r35check : CheckAC (cellPQ 34) r35E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r35dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r35psd0
  have p1 := upto_succ p0 r35psd1
  have p2 := upto_succ p1 r35psd2
  have p3 := upto_succ p2 r35psd3
  have p4 := upto_succ p3 r35psd4
  have p5 := upto_succ p4 r35psd5
  have p6 := upto_succ p5 r35psd6
  have p7 := upto_succ p6 r35psd7
  have p8 := upto_succ p7 r35psd8
  have p9 := upto_succ p8 r35psd9
  have p10 := upto_succ p9 r35psd10
  have p11 := upto_succ p10 r35psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r35tiles_ok
  exact checkAC_of_fast 93 94 34 50000000000000000000 876578125420 _ r35offS r35cv (cellPQ 34)
    r35PZ r35SC r35E r35Ml r35V r35fits (by norm_num) (by norm_num) r35cv_eq
    r35offS_eq r35bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r35SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨34, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r35side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
