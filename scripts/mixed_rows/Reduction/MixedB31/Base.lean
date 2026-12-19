/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedRowB
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB31.Data

/-!
# Proposition 3.7 (b) of Jaswal (2026), `mixed/b_n31_n0-20_R1.320.json`: row constants

The radius `R = Rn / Rd`, `En / Ed = R² - 1`, `ε q = qe` and the ramp flags of the cap-credit piece,
with the facts about them that the pair-piece, chart and row modules use. All numbers are generated
by script (`gen_rowb.py`) from the file's integers (sha256 `81d67b7caf47fdde`).
-/

@[expose] public section

set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false

namespace D4Packing.Reduction.MixedB31

open PackedBernstein D4Packing.Reduction D4Packing.PackingBounds

theorem G_pos : 0 < Gn Rn Rd := by decide

theorem En_pos : 0 < En := by decide

theorem Ed_pos : 0 < Ed := by decide

theorem hRv : (Rn : ℝ) / Rd = (33 / 25 : ℝ) := by norm_num [Rn, Rd]

theorem hR1 : 1 ≤ (Rn : ℝ) / Rd := by rw [hRv]; norm_num

theorem hR2 : (Rn : ℝ) / Rd ≤ 1.32 := by rw [hRv]; norm_num

theorem hE : (Ed : ℝ) * (((Rn : ℝ) / Rd) ^ 2 - 1) = En := by norm_num [Rn, Rd, En, Ed]

theorem mats_length : mats.length ≤ 11 := by decide +kernel

theorem mats_head : 1 ≤ (mats.getD 0 []).length := by decide +kernel

/-- `ε q = qe`: `ε = 10⁻⁶`. -/
def qe : ℤ := 100000000

theorem hqe : (qe : ℝ) * 10 ^ 6 = q := by norm_num [qe, q]

/-- The ramp flags of the cap-credit piece `[-1, -0.607]`. -/
def pfl0 : List Bool := [false, false, false, false, false]

theorem psok0 : sokQ pfl0 ((Rn : ℚ) / Rd) (-1) (-607 / 1000) = true := by decide +kernel

end D4Packing.Reduction.MixedB31
