/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r49Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r49Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_ladder_rho-0.6.json`
(sha256 `118c6c3bef68946880b9333b4168404d0ffbf696cb6aacd5205347ff906620f0`):
`CheckAC` for its parameters `ladder1Q`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r49bnd : engBnd r49PZ r49SC r49E < 2 ^ (84 - 1) := by decide +kernel

theorem r49zs : zsB r49E = true := by decide +kernel

theorem r49side : sideOK true r49E = true := by decide +kernel

theorem r49fits : RowFits ladder1Q r49PZ r49SC r49E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r49zs
  refine ⟨by norm_num [PZ.fits, ladder1Q, r49PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [ladder1Q, r49SC]

/-- **`CheckAC` for the row `low_ladder_rho-0.6.json`.** -/
theorem r49check : CheckAC ladder1Q r49E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r49dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r49psd0
  have p1 := upto_succ p0 r49psd1
  have p2 := upto_succ p1 r49psd2
  have p3 := upto_succ p2 r49psd3
  have p4 := upto_succ p3 r49psd4
  have p5 := upto_succ p4 r49psd5
  have p6 := upto_succ p5 r49psd6
  have p7 := upto_succ p6 r49psd7
  have p8 := upto_succ p7 r49psd8
  have p9 := upto_succ p8 r49psd9
  have p10 := upto_succ p9 r49psd10
  have p11 := upto_succ p10 r49psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r49tiles_ok
  exact checkAC_of_fast 84 89 38 50000000000000000000 594861728610 _ r49offS r49cv ladder1Q
    r49PZ r49SC r49E r49Ml r49V r49fits (by norm_num) (by norm_num) r49cv_eq
    r49offS_eq r49bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r49SC])
    hg hc hr true (by rw [ladderQ_toReal.1]; simp)
    (fun _ => by rw [ladderQ_toReal.1]; norm_num [ladder1]) r49side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
