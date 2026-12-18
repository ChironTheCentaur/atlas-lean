/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r48Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r48Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.3-0.49.json`
(sha256 `f9cb95be6a0782ff3b3da84ac500ff6137e242306f31de5a652f3ea682daaf65`):
`CheckAC` for its parameters `cellPQ 47`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r48bnd : engBnd r48PZ r48SC r48E < 2 ^ (88 - 1) := by decide +kernel

theorem r48zs : zsB r48E = true := by decide +kernel

theorem r48side : sideOK false r48E = true := by decide +kernel

theorem r48fits : RowFits cell47Q r48PZ r48SC r48E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r48zs
  refine ⟨by norm_num [PZ.fits, cell47Q, r48PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell47Q, r48SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.3-0.49.json`.** -/
theorem r48check : CheckAC (cellPQ 47) r48E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r48dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r48psd0
  have p1 := upto_succ p0 r48psd1
  have p2 := upto_succ p1 r48psd2
  have p3 := upto_succ p2 r48psd3
  have p4 := upto_succ p3 r48psd4
  have p5 := upto_succ p4 r48psd5
  have p6 := upto_succ p5 r48psd6
  have p7 := upto_succ p6 r48psd7
  have p8 := upto_succ p7 r48psd8
  have p9 := upto_succ p8 r48psd9
  have p10 := upto_succ p9 r48psd10
  have p11 := upto_succ p10 r48psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r48tiles_ok
  exact checkAC_of_fast 88 91 37 50000000000000000000 1064411045520 _ r48offS r48cv (cellPQ 47)
    r48PZ r48SC r48E r48Ml r48V r48fits (by norm_num) (by norm_num) r48cv_eq
    r48offS_eq r48bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r48SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨47, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r48side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
