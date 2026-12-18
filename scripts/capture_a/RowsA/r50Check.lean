/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r50Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r50Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_ladder_rho-0.45.json`
(sha256 `405fe925313835b6609c38f0726bb3fc2634104be3deac0e969eb76b685c5c94`):
`CheckAC` for its parameters `ladder2Q`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r50bnd : engBnd r50PZ r50SC r50E < 2 ^ (86 - 1) := by decide +kernel

theorem r50zs : zsB r50E = true := by decide +kernel

theorem r50side : sideOK true r50E = true := by decide +kernel

theorem r50fits : RowFits ladder2Q r50PZ r50SC r50E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r50zs
  refine ⟨by norm_num [PZ.fits, ladder2Q, r50PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [ladder2Q, r50SC]

/-- **`CheckAC` for the row `low_ladder_rho-0.45.json`.** -/
theorem r50check : CheckAC ladder2Q r50E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r50dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r50psd0
  have p1 := upto_succ p0 r50psd1
  have p2 := upto_succ p1 r50psd2
  have p3 := upto_succ p2 r50psd3
  have p4 := upto_succ p3 r50psd4
  have p5 := upto_succ p4 r50psd5
  have p6 := upto_succ p5 r50psd6
  have p7 := upto_succ p6 r50psd7
  have p8 := upto_succ p7 r50psd8
  have p9 := upto_succ p8 r50psd9
  have p10 := upto_succ p9 r50psd10
  have p11 := upto_succ p10 r50psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r50tiles_ok
  exact checkAC_of_fast 86 89 39 200000000000000000000 635545110261 _ r50offS r50cv ladder2Q
    r50PZ r50SC r50E r50Ml r50V r50fits (by norm_num) (by norm_num) r50cv_eq
    r50offS_eq r50bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r50SC])
    hg hc hr true (by rw [ladderQ_toReal.2.1]; simp)
    (fun _ => by rw [ladderQ_toReal.2.1]; norm_num [ladder2]) r50side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
