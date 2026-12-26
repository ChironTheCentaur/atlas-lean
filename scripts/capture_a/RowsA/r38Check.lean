/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r38Psd0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r38Psd1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastRow

/-! Class A row `low_t-0.4624-0.49_a-0.065-0.07.json`
(sha256 `ab33fcf324b268f4ea7348e05ff1d5a46edc376df0809335cfc0e54b43c06c20`):
`CheckAC` for its parameters `cellPQ 37`. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r38bnd : engBnd r38PZ r38SC r38E < 2 ^ (91 - 1) := by decide +kernel

theorem r38zs : zsB r38E = true := by decide +kernel

theorem r38side : sideOK false r38E = true := by decide +kernel

theorem r38fits : RowFits cell37Q r38PZ r38SC r38E := by
  obtain ⟨h1, h2, h3⟩ := zsB_spec _ r38zs
  refine ⟨by norm_num [PZ.fits, cell37Q, r38PZ], by decide, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, h1, h2, h3⟩ <;>
    norm_num [cell37Q, r38SC]

/-- **`CheckAC` for the row `low_t-0.4624-0.49_a-0.065-0.07.json`.** -/
theorem r38check : CheckAC (cellPQ 37) r38E.dec.toD := by
  obtain ⟨hg, hc, hr⟩ := r38dd_ok
  have p0 := upto_succ (upto_zero _ _ _) r38psd0
  have p1 := upto_succ p0 r38psd1
  have p2 := upto_succ p1 r38psd2
  have p3 := upto_succ p2 r38psd3
  have p4 := upto_succ p3 r38psd4
  have p5 := upto_succ p4 r38psd5
  have p6 := upto_succ p5 r38psd6
  have p7 := upto_succ p6 r38psd7
  have p8 := upto_succ p7 r38psd8
  have p9 := upto_succ p8 r38psd9
  have p10 := upto_succ p9 r38psd10
  have p11 := upto_succ p10 r38psd11
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := r38tiles_ok
  exact checkAC_of_fast 91 92 35 50000000000000000000 773196780538 _ r38offS r38cv (cellPQ 37)
    r38PZ r38SC r38E r38Ml r38V r38fits (by norm_num) (by norm_num) r38cv_eq
    r38offS_eq r38bnd (tiles6_all _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5)
    (by norm_num [r38SC])
    hg hc hr false (by rw [cellPQ_toReal]; exact Or.inl ⟨37, rfl⟩)
    (fun h => absurd h Bool.false_ne_true) r38side
    (all_of_upto (m := 12) (by decide) p11)

end SpherePackingDimensionFour.Capture.RowsA
