/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r51Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r51Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_ladder_rho-0.3.json`
(sha256 `895ef69bd38cab90bd9174859f2c4e77dee921ce552078ca5da5bdbec6801662`):
`CheckAC` for its parameters `ladder3Q`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r51bnd : engBnd r51PZ r51SC r51E < 2 ^ (83 - 1) := by decide +kernel

theorem r51zs : zsB r51E = true := by decide +kernel

theorem r51side : sideOK true r51E = true := by decide +kernel

theorem r51fits : RowFits ladder3Q r51PZ r51SC r51E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r51zs
  refine ⟨by norm_num [PZ.fits, ladder3Q, r51PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [ladder3Q, r51SC]

/-- **`CheckAC` for the row `low_ladder_rho-0.3.json`.** -/
theorem r51check : CheckAC ladder3Q r51E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r51dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r51psd0
  have p1 := upto_succ p0 r51psd1
  have p2 := upto_succ p1 r51psd2
  have p3 := upto_succ p2 r51psd3
  have p4 := upto_succ p3 r51psd4
  have p5 := upto_succ p4 r51psd5
  have p6 := upto_succ p5 r51psd6
  have p7 := upto_succ p6 r51psd7
  have p8 := upto_succ p7 r51psd8
  have p9 := upto_succ p8 r51psd9
  have p10 := upto_succ p9 r51psd10
  have p11 := upto_succ p10 r51psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r51tiles_ok
  exact checkAC_of_fast 83 90 40 50000000000000000000 899953449493 _ r51offS r51cv ladder3Q
    r51PZ r51SC r51E r51Ml r51V r51fits (by norm_num) (by norm_num) r51cv_eq
    r51offS_eq r51bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r51SC])
    hg hc hr true (by rw [ladderQ_toReal.2.2]; simp)
    (fun _ => by rw [ladderQ_toReal.2.2]; norm_num [ladder3]) r51side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
